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
# Hop 1 (`comOTProtocol` ↔ `midMachine`): Receiver Stage-1 Phases

Proves exact `0`-error single-step `midKernel` intertwining for `stage1Init` and `stage1Delta`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Phase 6: Eager `stage1Init` (`lensU`) -/

/-- Every Stage-1 mask slot `uSlot c κ otId` lies in the scratch region (`≥ c`). -/
theorem uSlot_not_lt_cap (c κ otId : ℕ) : ¬(uSlot c κ otId < c) := by
  unfold uSlot otBase; omega

private theorem realOf_lensU_indep_stage1Init {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData}
    (hph : sim.simRecv sender otId = .stage1Init d) (v : Bool) (τ : FullTape (otCap κ) κ) :
    realOf C (cap κ) (otCap κ) κ sim ideal track ((lensU sender ⟨otId, hot⟩).set τ v) =
      realOf C (cap κ) (otCap κ) κ sim ideal track τ := by
  let τ' := (lensU sender ⟨otId, hot⟩).set τ v
  have hDel0 : (track sender otId).rOpenedDelta = 0 := by
    simpa [hph] using (hInv.recvSlot sender hr otId hot).rOpenedDeltaEq
  have hSameOther : ∀ s' ot',
      (getSlotTape τ' s' ot').a = (getSlotTape τ s' ot').a ∧
      (getSlotTape τ' s' ot').cS = (getSlotTape τ s' ot').cS ∧
      (getSlotTape τ' s' ot').b = (getSlotTape τ s' ot').b := fun s' ot' => by
    dsimp only [τ', lensU]; rw [getSlotTape_update_eq]; split_ifs <;> simp
  have hB : ∀ s' ot' r,
      effB C κ s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') r =
        effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r := fun s' ot' r => by
    by_cases hso : s' = sender ∧ ot' = otId
    · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
      unfold effB; dsimp only; rw [hDel0, (hSameOther sender otId).2.2]
      simp only [Nat.not_lt_zero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · have hl : getSlotTape τ' s' ot' = getSlotTape τ s' ot' := by
        dsimp only [τ', lensU]; exact getSlotTape_update_of_ne τ (by tauto) _
      rw [hl]
  have hY : ∀ s' ot' r,
      effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r :=
    fun s' ot' r => by
      unfold effY; dsimp only; rw [hB]
      split_ifs <;> [rfl; exact effA_congr_tapeA (hSameOther s' ot').1 _ _]
  have hA : ∀ s' ot' r b,
      effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r b :=
    fun s' ot' r b => effA_congr_tapeA (hSameOther s' ot').1 r b
  have hCS : ∀ s' ot' p, effCS κ (track s' ot') (getSlotTape τ' s' ot') p =
      effCS κ (track s' ot') (getSlotTape τ s' ot') p := fun s' ot' p => by
    unfold effCS; rw [(hSameOther s' ot').2.1]
  have hmkS : ∀ s' ot' d0 nR nP,
      realSenderData C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') d0 nR nP =
        realSenderData C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') d0 nR
          nP := fun s' ot' d0 nR nP => by
    unfold realSenderData; simp only [hA, hCS]
  dsimp only [τ'] at hA hCS hB hY hmkS
  refine realOf_ext (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (fun s' ot' => by unfold realSenderPhase; simp only [hmkS])
    (fun s' ot' => by
      unfold realRecvPhase; by_cases hr' : (1 - s') ∈ C
      · simp [hr']
      · simp only [hr', ↓reduceIte]
        by_cases hso : s' = sender ∧ ot' = otId
        · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
          simp only [hph]; congr 1; unfold realRecvData
          simp only [hB, hY, Bool.false_eq_true, Nat.not_lt_zero, ↓reduceIte]
        · have hl : getSlotTape τ' s' ot' = getSlotTape τ s' ot' := by
            dsimp only [τ', lensU]; exact getSlotTape_update_of_ne τ (by tauto) _
          rw [hl])
    (fun p => by
      unfold realBank; by_cases hpC : p ∈ C
      · simp [hpC]
      · simp only [hpC, ↓reduceIte, HComState.mk.injEq, true_and, and_true]
        funext id; by_cases hid : id < cap κ
        · simp [hid]
        · simp only [hid, ↓reduceIte]
          cases hBit : (sim.simHCom.hcom.bank p).bits id
          · rfl
          · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            have hlt := (hInv.bankRel p).simBitsLt id (by simp [hBit])
            have hGe : cap κ ≤ id := by omega
            unfold effScratchBit effScratchOff; dsimp only
            split_ifs with h1 h2 h3 h4 h5 h6
            · exact hA ..
            · exact hCS ..
            · exact hB ..
            · exact hY ..
            · by_cases hso : (1 - p) = sender ∧ slotOTId (cap κ) κ id = otId
              · rcases hso with ⟨hpEq, hotEq⟩
                have hOcc := (hInv.bankRel p).honestScratchBits hpC id hGe hlt false (by
                  unfold scratchOcc
                  simp only [h1, h2, h3, ↓reduceIte]
                  simp only [h5, ↓reduceIte, hotEq, hpEq, hph, recvULim])
                rw [hBit] at hOcc; cases hOcc
              · have hl : getSlotTape τ' (1 - p) (slotOTId (cap κ) κ id) =
                    getSlotTape τ (1 - p) (slotOTId (cap κ) κ id) := by
                  dsimp only [τ', lensU]; exact getSlotTape_update_of_ne τ (by tauto) _
                rw [hl]
            · by_cases hso : (1 - p) = sender ∧ slotOTId (cap κ) κ id = otId
              · rcases hso with ⟨hpEq, hotEq⟩
                have hOcc := (hInv.bankRel p).honestScratchBits hpC id hGe hlt false (by
                  unfold scratchOcc
                  simp only [h1, h2, h3, ↓reduceIte]
                  simp only [h5, ↓reduceIte, hotEq, hpEq, hph, recvWireLim,
                    Nat.not_lt_zero, decide_false])
                rw [hBit] at hOcc; cases hOcc
              · have hl : getSlotTape τ' (1 - p) (slotOTId (cap κ) κ id) =
                    getSlotTape τ (1 - p) (slotOTId (cap κ) κ id) := by
                  dsimp only [τ', lensU]; exact getSlotTape_update_of_ne τ (by tauto) _
                rw [hl]
            · by_cases hso : (1 - p) = sender ∧ slotOTId (cap κ) κ id = otId
              · rcases hso with ⟨hpEq, hotEq⟩
                have hOcc := (hInv.bankRel p).honestScratchBits hpC id hGe hlt false (by
                  unfold scratchOcc
                  simp only [h1, h2, h3, ↓reduceIte]
                  simp only [h5, ↓reduceIte, hotEq, hpEq, hph, recvWireLim,
                    Nat.not_lt_zero, decide_false])
                rw [hBit] at hOcc; cases hOcc
              · have hl : getSlotTape τ' (1 - p) (slotOTId (cap κ) κ id) =
                    getSlotTape τ (1 - p) (slotOTId (cap κ) κ id) := by
                  dsimp only [τ', lensU]; exact getSlotTape_update_of_ne τ (by tauto) _
                rw [hl])
    (fun _ _ => rfl)
    (fun dir sid => by
      unfold realFotEntry
      cases sim.simFOT dir sid with
      | none => rfl
      | some st =>
        simp only [Option.map_some, Option.some.injEq]
        split_ifs <;> simp only [hA, hB])

private theorem stage1Init_pt {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData}
    (hph : sim.simRecv sender otId = .stage1Init d) (τ : FullTape (otCap κ) κ) :
    let sim' := (sim.commitSlot (1 - sender) (uSlot (cap κ) κ otId) false).setRecv
      sender otId (.stage1Delta d 0)
    let L := lensU (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    (ProbOracleComp.runWith (realSubOracle C)
        (handleRecvStep (cap κ) κ sender otId real.hyb)
        (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
      ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    unifBool.eval.map fun u =>
      ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track (L.set τ u))) := by
  intro sim' L real
  let r := 1 - sender
  have hR0 := hInv.recvSlot sender hr otId hot
  have hD0 : (track sender otId).rOpenedD = false := by simpa [hph] using hR0.rOpenedDEq
  have hUOff : 9 * numPairs κ < comOTStride κ := by unfold comOTStride; omega
  have hULt : uSlot (cap κ) κ otId < cap κ + otCap κ * comOTStride κ := otBase_add_lt hot hUOff
  have hUGe : ¬(uSlot (cap κ) κ otId < cap κ) := uSlot_not_lt_cap (cap κ) κ otId
  have hUNone : (sim.simHCom.hcom.bank r).bits (uSlot (cap κ) κ otId) = none := by
    have hOcc := (hInv.bankRel r).honestScratchBits hr _ (by omega) hULt false (by
      unfold uSlot; rw [slotOTId_eq_of_offset hUOff, slotOff_eq_of_offset hUOff, fin2_sub_self]
      simp only [scratchOcc, show ¬(9 * numPairs κ < 4 * numPairs κ) by omega,
        show ¬(9 * numPairs κ < 5 * numPairs κ) by omega,
        show ¬(9 * numPairs κ < 9 * numPairs κ) by omega, ↓reduceIte, hph, recvULim])
    cases h : (sim.simHCom.hcom.bank r).bits _ <;> simp [h] at hOcc ⊢
  have hPh : real.hyb.recvPhase sender otId =
      .stage1Init (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0) := by
    simp [real, realOf, realRecvPhase, hr, hph]
  simp only [handleRecvStep, hPh]
  rw [ProbOracleComp.runWith_sample_bind]
  simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, PMF.pure_bind,
    ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
  erw [PMF.bind_pure_comp]
  refine congrArg (PMF.map · _) (funext fun u => ?_)
  simp only [Prod.mk.injEq, true_and]; congr 1
  let τ' := L.set τ u
  have hIndep := realOf_lensU_indep_stage1Init hInv hr hot hph u τ
  have hEffU : effU sender otId ideal (track sender otId) (getSlotTape τ' sender otId) = u := by
    simp [effU, hD0, τ', L, lensU, getSlotTape, hot, updateSlotTape_self]
  have hCap' : (realBank C (cap κ) (otCap κ) κ sim ideal track τ' (1 - sender)).cap =
      cap κ + otCap κ * comOTStride κ := by
    simp [realBank, hr, (hInv.bankRel (1 - sender)).simCap]
  have hRU' : (realBank C (cap κ) (otCap κ) κ sim ideal track τ' (1 - sender)).bits
      (uSlot (cap κ) κ otId) = none := by
    simpa [realBank, hr, hUGe] using hUNone
  have hSimSender : sim'.simSender = sim.simSender := rfl
  have hSimFOT : sim'.simFOT = sim.simFOT := rfl
  have hSimAnd : sim'.simHCom.andSlots = sim.simHCom.andSlots := rfl
  have hSimBankNe : ∀ p ≠ 1 - sender, sim'.simHCom.hcom.bank p = sim.simHCom.hcom.bank p :=
    fun p hne => by
      simp [sim', ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
        Function.update_of_ne hne]
  have hSimBankSelf : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with
        bits := Function.update (sim.simHCom.hcom.bank (1 - sender)).bits
          (uSlot (cap κ) κ otId) (some false) } := by
    simp [sim', ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank]
  have hSimRecvSelf : sim'.simRecv sender otId = .stage1Delta d 0 := by
    simp [sim', ComOTSimState.setRecv]
  have hA_sim' : ∀ s' ot' r' b',
      effA C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r' b' =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r' b' :=
          fun s' ot' r' b' => by
    by_cases h1 : (1 - s') ∈ C
    · have hne : 1 - s' ≠ 1 - sender := fun h => hr (by rwa [← h])
      exact effA_congr_fields (sim₁ := sim') (sim₂ := sim) rfl
        (by rw [hSimBankNe _ hne]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl r' b'
    · have hraw : ∀ r₀ b₀, rawA sim' κ s' ot' (getSlotTape τ' s' ot') r₀ b₀ =
          rawA sim κ s' ot' (getSlotTape τ' s' ot') r₀ b₀ := fun _ _ => rfl
      have hbo : ∀ j br, blockOthers C κ s' ot' sim' (track s' ot') (getSlotTape τ' s' ot') j br =
          blockOthers C κ s' ot' sim (track s' ot') (getSlotTape τ' s' ot') j br := fun _ _ => rfl
      have hb0 : ∀ br, block0Val C κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') br =
          block0Val C κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') br := fun _ => rfl
      unfold effA; cases decodeRot κ r' with
      | mk j k side => dsimp only; simp only [h1, ↓reduceIte, hraw, hbo, hb0]
  have hY_sim' : ∀ s' ot' r',
      effY C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r' =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r' :=
    fun s' ot' r' => by unfold effY; dsimp only; split_ifs <;> [rfl; exact hA_sim' ..]
  have hZ_sim' : ∀ s' ot',
      effZ C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') :=
    fun s' ot' => funext fun j' => by
      unfold effZ effBlockY; dsimp only
      by_cases hj' : j' < majWidth κ
      · simp only [hj', ↓reduceIte]
        exact congrArg (· ^^ _) (xorRange_congr fun k' _ => hY_sim' s' ot' _)
      · simp only [hj', ↓reduceIte]
  have hScr_sim' : ∀ p id,
      effScratchBit C (cap κ) (otCap κ) κ sim' ideal track τ' p id =
        effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ' p id := fun p id => by
    unfold effScratchBit effScratchOff; dsimp only; split_ifs
    · exact hA_sim' ..
    · rfl
    · rfl
    · exact hY_sim' ..
    · rfl
    · exact congrFun (hZ_sim' ..) _
    · unfold effWire; rw [hZ_sim']
  have hRealEq : real = realOf C (cap κ) (otCap κ) κ sim ideal track τ' := hIndep.symm
  rw [hRealEq]
  dsimp only [realOf, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
    ComOTHybridState.setRecv]
  simp only [hCap', hULt, hRU', decide_true, Option.isNone_none, Bool.and_self, ↓reduceIte]
  have hmkS : ∀ s' ot' d0 nR nP,
      realSenderData C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') d0 nR nP =
        realSenderData C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') d0 nR
          nP :=
    fun s' ot' d0 nR nP => by unfold realSenderData; simp only [hA_sim']
  dsimp only [τ'] at hmkS hA_sim' hY_sim' hZ_sim' hScr_sim' hEffU
  rw [RealFlatState.mk.injEq]; refine ⟨?_, ?_, ?_⟩
  · congr 1
    · funext s' ot'; unfold realSenderPhase; dsimp only [τ']; simp only [hSimSender, hmkS]
    · funext s' ot'; by_cases hEq : s' = sender ∧ ot' = otId
      · obtain ⟨hsEq, hotEq⟩ := hEq; subst s'; subst ot'
        simp only [Function.update_self, realRecvPhase, hr, ↓reduceIte, hSimRecvSelf]
        have hT : realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ' sender otId) d (numRots κ) (numRots κ) false 0 =
            realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
              (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0 := by
          have hP := congrFun (congrFun (congrArg (fun x => x.hyb.recvPhase) hIndep) sender) otId
          simpa [realOf, realRecvPhase, hr, hph] using hP
        congr 1; rw [← hT]; unfold realRecvData; dsimp only [τ']; congr 1
        · funext r'; split_ifs <;> [exact (hY_sim' sender otId r').symm; rfl]
        · exact hEffU.symm
      · have hne : s' ≠ sender ∨ ot' ≠ otId := not_and_or.mp hEq
        have hUpd : ∀ v, Function.update (fun s ot => realRecvPhase C (cap κ) κ s ot sim ideal
              (track s ot) (getSlotTape τ' s ot)) sender
            (Function.update (fun ot => realRecvPhase C (cap κ) κ sender ot sim ideal
              (track sender ot) (getSlotTape τ' sender ot)) otId v) s' ot' =
            realRecvPhase C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') :=
              fun v => by
          exact update₂_of_ne _ sender s' otId ot' _ hne
        rw [hUpd]; unfold realRecvPhase realRecvData effWire; dsimp only [τ']
        have hSimRecvNe : sim'.simRecv s' ot' = sim.simRecv s' ot' := by
          simp [sim', setRecv_ne _ sender s' otId ot' _ hne, ComOTSimState.commitSlot,
            ComOTSimState.setBank]
        rw [hSimRecvNe]; simp only [hY_sim', hZ_sim']
  · rw [HComAndState.mk.injEq]
    refine ⟨?_, by funext p idD; simp only [hSimAnd]⟩
    rw [HCom2State.mk.injEq]; funext p
    by_cases hpr : p = 1 - sender
    · subst hpr; rw [Function.update_self]; unfold realBank
      simp only [hr, ↓reduceIte, hSimBankSelf, (hInv.bankRel (1 - sender)).simCap,
        HComState.mk.injEq, true_and, and_true]
      funext id; by_cases hEq : id = uSlot (cap κ) κ otId
      · subst hEq; dsimp only [τ']
        simp only [Function.update_self, hUGe, ↓reduceIte, Option.isSome_some,
          effScratchBit_uSlot C (cap κ) (otCap κ) κ sim' ideal track (L.set τ u) sender otId, hEffU]
      · rw [Function.update_of_ne hEq, Function.update_of_ne hEq]
        by_cases hid : id < cap κ
        · simp [hid]
        · dsimp only [τ']; simp only [hid, ↓reduceIte, hScr_sim']
    · rw [Function.update_of_ne hpr]; unfold realBank; by_cases hpC : p ∈ C
      · simp [hpC, hSimBankNe p hpr]
      · simp only [hpC, ↓reduceIte, hSimBankNe p hpr, HComState.mk.injEq, true_and, and_true]
        funext id; by_cases hid : id < cap κ
        · simp [hid]
        · dsimp only [τ']; simp only [hid, ↓reduceIte, hScr_sim']
  · funext dir sid; unfold realFotEntry; rw [hSimFOT]; dsimp only [τ']
    cases sim.simFOT dir sid with
    | none => rfl
    | some st =>
      simp only [Option.map_some, Option.some.injEq]
      split_ifs <;> simp only [hA_sim']

private theorem midKernel_recvStep_stage1Init {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData}
    (hph : sim.simRecv sender otId = .stage1Init d) :
    let sim' := (sim.commitSlot (1 - sender) (uSlot (cap κ) κ otId) false).setRecv
      sender otId (.stage1Delta d 0)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
      ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track τ)) := by
  intro sim'
  let L := lensU (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩
  calc (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind _
      = (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind fun τ =>
          unifBool.eval.map fun u =>
            ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track (L.set τ u))) :=
        congrArg (PMF.bind _ ·) (funext fun τ => stage1Init_pt hInv hr hot hph τ)
    _ = _ :=
        L.uniform_bind_eager fun τ =>
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track τ))

/-! ### Phase 7: `stage1Delta` (`L_bSurv.uniform_bind_xor_set`) -/

private theorem stage1Delta_effB_old {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .stage1Delta d idx) (τ : FullTape (otCap κ) κ) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let hidx : idx < numPairs κ := by simpa [hph] using (hInv.recvSlot sender hr otId hot).idxBounds
    let hdec := decodePair_lt hidx
    let hrot : rotIdx κ j k sSide < numRots κ := rotIdx_lt hdec.1 hdec.2 sSide
    effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId)
      (rotIdx κ j k sSide) =
      (lensB (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨rotIdx κ j k sSide, hrot⟩).get τ := by
  intro j k sSide hidx hdec hrot
  have hR0 := hInv.recvSlot sender hr otId hot
  have hDel0 : (track sender otId).rOpenedDelta = idx := by simpa [hph] using hR0.rOpenedDeltaEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hAudSide : (track sender otId).rAudSide idx = (d.cSBits idx ^^ d.cRBits idx) :=
    hT0.2.2.1 idx (by simp [hph, SimRecvPhase.stage, hidx])
  have hsSideEq : sSide = !(track sender otId).rAudSide idx := by simp [sSide, hAudSide]
  rw [effB_eq_match, decodeRot_rotIdx hdec.2]; dsimp only
  rw [show pairIdx κ j k = idx from pairIdx_decodePair κ idx]
  have hNeS : (sSide == (track sender otId).rAudSide idx) = false := by
    rw [hsSideEq]; cases (track sender otId).rAudSide idx <;> rfl
  simp [hNeS, hDel0, hrot, lensB, getSlotTape, hot]

private theorem stage1Delta_effB_rel {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .stage1Delta d idx) (deltaVal : Bool)
    (τ₁ τ₂ : FullTape (otCap κ) κ) (r' : ℕ) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let hidx : idx < numPairs κ := by simpa [hph] using (hInv.recvSlot sender hr otId hot).idxBounds
    let hdec := decodePair_lt hidx
    let hrot : rotIdx κ j k sSide < numRots κ := rotIdx_lt hdec.1 hdec.2 sSide
    let tr' := track.set sender otId
      { track sender otId with
        rOpenedDelta := idx + 1, rDelta := Function.update (track sender otId).rDelta idx deltaVal }
    effU sender otId ideal (track sender otId) (getSlotTape τ₁ sender otId) =
      effU sender otId ideal (track sender otId) (getSlotTape τ₂ sender otId) →
    (getSlotTape τ₂ sender otId).b ⟨rotIdx κ j k sSide, hrot⟩ =
      (deltaVal ^^ effU sender otId ideal (track sender otId) (getSlotTape τ₁ sender otId)) →
    (∀ i : Fin (numRots κ), i ≠ ⟨rotIdx κ j k sSide, hrot⟩ →
      (getSlotTape τ₁ sender otId).b i = (getSlotTape τ₂ sender otId).b i) →
    effB C κ sender otId ideal (tr' sender otId) (getSlotTape τ₁ sender otId) r' =
      effB C κ sender otId ideal (track sender otId) (getSlotTape τ₂ sender otId) r' := by
  intro j k sSide hidx hdec hrot tr' hUEq hHitB hOtherB
  have hR0 := hInv.recvSlot sender hr otId hot
  have hDel0 : (track sender otId).rOpenedDelta = idx := by simpa [hph] using hR0.rOpenedDeltaEq
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hAudSide : (track sender otId).rAudSide idx = (d.cSBits idx ^^ d.cRBits idx) :=
    hT0.2.2.1 idx (by simp [hph, SimRecvPhase.stage, hidx])
  have hsSideEq : sSide = !(track sender otId).rAudSide idx := by simp [sSide, hAudSide]
  rw [effB_eq_match, effB_eq_match]
  cases hD' : decodeRot κ r' with
  | mk j' k' side' =>
    dsimp only
    by_cases hHit : pairIdx κ j' k' = idx ∧ side' = !(track sender otId).rAudSide idx
    · rcases hHit with ⟨hpE, hsE⟩
      have hrEq : r' = rotIdx κ j k sSide := by
        simpa [j, k, hsSideEq] using eq_rotIdx_of_decodeRot hD' hpE hsE
      subst hrEq; rw [decodeRot_rotIdx hdec.2] at hD'; cases hD'
      rw [show pairIdx κ j k = idx from pairIdx_decodePair κ idx]
      have hNeS : (sSide == (track sender otId).rAudSide idx) = false := by
        rw [hsSideEq]; cases (track sender otId).rAudSide idx <;> rfl
      have hEqS : (sSide == !(track sender otId).rAudSide idx) = true := by
        rw [hsSideEq]; simp
      simp only [tr', MidTrack.set_self, hNeS, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        hDel0, Nat.lt_irrefl, decide_false, Bool.false_and, Nat.lt_succ_self, decide_true, hEqS,
        Bool.and_self, Function.update_self, hrot, ↓reduceDIte]
      rw [show effU sender otId ideal
        { track sender otId with
          rOpenedDelta := idx + 1,
          rDelta := Function.update (track sender otId).rDelta idx deltaVal }
        (getSlotTape τ₁ sender otId) =
        effU sender otId ideal (track sender otId) (getSlotTape τ₁ sender otId) from rfl, hHitB]
    · have h2 : (decide (pairIdx κ j' k' < idx + 1) &&
          (side' == !(track sender otId).rAudSide (pairIdx κ j' k'))) =
          (decide (pairIdx κ j' k' < idx) &&
          (side' == !(track sender otId).rAudSide (pairIdx κ j' k'))) := by
        by_cases hpe : pairIdx κ j' k' = idx
        · have hns : side' ≠ !(track sender otId).rAudSide idx := fun h => hHit ⟨hpe, h⟩
          simp [hpe, hns]
        · by_cases hlt' : pairIdx κ j' k' < idx
          · simp [hlt', show pairIdx κ j' k' < idx + 1 by omega]
          · simp [hlt', show ¬(pairIdx κ j' k' < idx + 1) by omega]
      simp only [tr', MidTrack.set_self, hDel0, h2]
      cases (decide (if sender ∈ C then pairIdx κ j' k' < (track sender otId).rCoinSent
          else pairIdx κ j' k' < (track sender otId).rAudited) &&
          (side' == (track sender otId).rAudSide (pairIdx κ j' k')))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hC1 : (decide (pairIdx κ j' k' < idx) &&
            (side' == !(track sender otId).rAudSide (pairIdx κ j' k'))) = true
        · have hne : pairIdx κ j' k' ≠ idx := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hC1; exact Nat.ne_of_lt hC1.1
          simp only [hC1, ↓reduceIte, Function.update_of_ne hne]
          rw [show effU sender otId ideal
            { track sender otId with
              rOpenedDelta := idx + 1,
              rDelta := Function.update (track sender otId).rDelta idx deltaVal }
            (getSlotTape τ₁ sender otId) =
            effU sender otId ideal (track sender otId) (getSlotTape τ₁ sender otId) from rfl,
            hUEq]
        · simp only [hC1, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : r' < numRots κ
          · simp only [h4, ↓reduceDIte]
            have hneR : (⟨r', h4⟩ : Fin (numRots κ)) ≠ ⟨rotIdx κ j k sSide, hrot⟩ := fun h => by
              have hEq : r' = rotIdx κ j k sSide := congrArg Fin.val h
              subst hEq; rw [decodeRot_rotIdx hdec.2] at hD'; cases hD'
              exact hHit ⟨pairIdx_decodePair κ idx, hsSideEq⟩
            exact hOtherB ⟨r', h4⟩ hneR
          · simp [h4]
      · simp only [↓reduceIte]

private theorem stage1Delta_effB_same {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .stage1Delta d idx) (τ : FullTape (otCap κ) κ) (r' : ℕ) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let hidx : idx < numPairs κ := by simpa [hph] using (hInv.recvSlot sender hr otId hot).idxBounds
    let hdec := decodePair_lt hidx
    let hrot : rotIdx κ j k sSide < numRots κ := rotIdx_lt hdec.1 hdec.2 sSide
    let L := lensB (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨rotIdx κ j k sSide, hrot⟩
    let deltaVal :=
        L.get τ ^^ effU sender otId ideal (track sender otId) (getSlotTape τ sender otId)
    let tr' := track.set sender otId
      { track sender otId with
        rOpenedDelta := idx + 1, rDelta := Function.update (track sender otId).rDelta idx deltaVal }
    effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId) r' =
      effB C κ sender otId ideal (tr' sender otId) (getSlotTape τ sender otId) r' := by
  intro j k sSide hidx hdec hrot L deltaVal tr'
  refine (stage1Delta_effB_rel hInv hr hot hph deltaVal τ τ r' rfl ?_ (fun _ _ => rfl)).symm
  dsimp only [deltaVal, L, lensB, getSlotTape]
  simp only [hot, ↓reduceDIte]
  cases (τ sender ⟨otId, hot⟩).b ⟨rotIdx κ j k sSide, hrot⟩ <;>
    cases effU sender otId ideal (track sender otId) (τ sender ⟨otId, hot⟩) <;> rfl

private theorem stage1Delta_step {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .stage1Delta d idx) (τ : FullTape (otCap κ) κ) :
    let r := 1 - sender
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let hidx : idx < numPairs κ := by simpa [hph] using (hInv.recvSlot sender hr otId hot).idxBounds
    let hdec := decodePair_lt hidx
    let hrot : rotIdx κ j k sSide < numRots κ := rotIdx_lt hdec.1 hdec.2 sSide
    let L := lensB (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨rotIdx κ j k sSide, hrot⟩
    let ld := [bSlot (cap κ) κ otId j k sSide, uSlot (cap κ) κ otId]
    let deltaVal :=
        L.get τ ^^ effU sender otId ideal (track sender otId) (getSlotTape τ sender otId)
    let sim' :=
      let s1 := sim.openSlot r ld deltaVal
      let d' : SimRecvData := { d with deltaBits := Function.update d.deltaBits idx deltaVal }
      let next :=
          if idx + 1 < numPairs κ then SimRecvPhase.stage1Delta d' (idx + 1) else .stage2Z d' 0
      s1.setRecv sender otId next
    let tr' := track.set sender otId
      { track sender otId with
        rOpenedDelta := idx + 1, rDelta := Function.update (track sender otId).rDelta idx deltaVal }
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let newPh := realRecvPhase C (cap κ) κ sender otId sim' ideal
      (tr' sender otId) (getSlotTape τ sender otId)
    let newBank := { real.hcom.hcom.bank r with
      opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
        else (sim'.simHCom.hcom.bank r).opened l }
    (ProbOracleComp.runWith (realSubOracle C)
        (handleRecvStep (cap κ) κ sender otId real.hyb)
        (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
      ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C
        { real with
          hyb := real.hyb.setRecv sender otId newPh
          hcom := { real.hcom with
            hcom := { bank := Function.update real.hcom.hcom.bank r newBank } } }) := by
  intro r j k sSide hidx hdec hrot L ld deltaVal sim' tr' real newPh newBank
  have hBGe : ¬(bSlot (cap κ) κ otId j k sSide < cap κ) := by unfold bSlot otBase; omega
  have hUGe : ¬(uSlot (cap κ) κ otId < cap κ) := uSlot_not_lt_cap (cap κ) κ otId
  have hLdNU : ld.all (· < cap κ) = false := by simp [ld, hBGe]
  have hBOcc : ((sim.simHCom.hcom.bank r).bits (bSlot (cap κ) κ otId j k sSide)).isSome = true := by
    have hLt := bSlot_lt (c := cap κ) (oc := otCap κ) (side := sSide) hot hdec.1 hdec.2
    have hOff : 5 * numPairs κ + 2 * rotIdx κ j k sSide < comOTStride κ := by
      unfold numRots at hrot; unfold comOTStride; omega
    have hEq : bSlot (cap κ) κ otId j k sSide =
        otBase (cap κ) κ otId + (5 * numPairs κ + 2 * rotIdx κ j k sSide) := by
      unfold bSlot; omega
    refine (hInv.bankRel r).honestScratchBits hr _ (by unfold bSlot otBase; omega) hLt true ?_
    rw [hEq, slotOTId_eq_of_offset hOff, slotOff_eq_of_offset hOff, fin2_sub_self]
    simp only [scratchOcc,
      show ¬(5 * numPairs κ + 2 * rotIdx κ j k sSide < 4 * numPairs κ) by omega,
      show ¬(5 * numPairs κ + 2 * rotIdx κ j k sSide < 5 * numPairs κ) by omega,
      show 5 * numPairs κ + 2 * rotIdx κ j k sSide < 9 * numPairs κ by
        unfold numRots at hrot; omega,
      show (5 * numPairs κ + 2 * rotIdx κ j k sSide - 5 * numPairs κ) % 2 = 0 by omega,
      show (5 * numPairs κ + 2 * rotIdx κ j k sSide - 5 * numPairs κ) / 2 =
        rotIdx κ j k sSide by omega,
      ↓reduceIte, hph, recvBLim, hrot, decide_true]
  have hUOcc : ((sim.simHCom.hcom.bank r).bits (uSlot (cap κ) κ otId)).isSome = true :=
    uSlot_bits_isSome hInv hr hot (by simp [hph]) (by simp [hph, recvULim])
  have hEffB_old := stage1Delta_effB_old hInv hr hot hph τ
  dsimp only at hEffB_old
  let rd := realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
    (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true 0
  have hPh : real.hyb.recvPhase sender otId = .stage1Delta rd idx := by
    simp [rd, real, realOf, realRecvPhase, hr, hph]
  have hAllC : (real.hcom.hcom.bank r).allCommitted ld = true := by
    simp [HComState.allCommitted, ld, real, realOf, realBank, r, hr, hBGe, hUGe, hBOcc, hUOcc]
  have hXor : xorBits (real.hcom.hcom.bank r).bits ld = deltaVal := by
    have hEffB_j : effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId)
        (rotIdx κ j k sSide) = L.get τ := hEffB_old
    have hSc := effScratchBit_bSlot (otId := otId) C (cap κ) (otCap κ) κ sim ideal track τ sender
      hdec.1 hdec.2 sSide
    change effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ (1 - sender)
      (bSlot (cap κ) κ otId j k sSide) =
      effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId)
        (rotIdx κ j k sSide) at hSc
    simp [xorBits, ld, real, realOf, realBank, r, hr, hBGe, hUGe, hBOcc, hUOcc, hSc,
      effScratchBit_uSlot C (cap κ) (otCap κ) κ sim ideal track τ sender otId,
      hEffB_j, deltaVal, L]
  have hcS : rd.cSBits = d.cSBits := rfl
  have hcR : rd.cRBits = d.cRBits := rfl
  dsimp only [r, ld, j, k, sSide] at hAllC hXor
  simp only [handleRecvStep, hPh, hcS, hcR, ProbOracleComp.runWith_bind, realSubOracle_qHCom hr,
    HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, r, hAllC, ↓reduceIte,
    hXor, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  congr 1; simp only [Prod.mk.injEq, true_and]; congr 1
  rw [RealFlatState.mk.injEq]; refine ⟨?_, ?_, rfl⟩
  · congr 1
    dsimp only [newPh, realRecvPhase, sim', ComOTSimState.setRecv]
    simp only [hr, ↓reduceIte, Function.update_self]
    have hDataEq :
        { realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true 0 with
          deltaBits := Function.update d.deltaBits idx
            ((if rotIdx κ j k sSide < numRots κ then
                effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId)
                  (rotIdx κ j k sSide)
              else false) ^^
              effU sender otId ideal (track sender otId) (getSlotTape τ sender otId)) } =
        realRecvData C (cap κ) κ sender otId sim' ideal (tr' sender otId)
          (getSlotTape τ sender otId)
          { d with deltaBits := Function.update d.deltaBits idx deltaVal }
          (numRots κ) (numRots κ) true 0 := by
      unfold realRecvData; dsimp only; congr 1
      · funext r'; split_ifs <;> [exact stage1Delta_effB_same hInv hr hot hph τ r'; rfl]
      · funext r'; split_ifs with hlt
        · unfold effY; dsimp only; rw [stage1Delta_effB_same hInv hr hot hph τ r']; split_ifs
          · rfl
          · exact effA_congr_fields (sim₁ := sim) (sim₂ := sim') rfl
              (by simp [r, sim', ComOTSimState.setRecv, ComOTSimState.openSlot,
                ComOTSimState.setBank])
              rfl rfl (by simp [tr', MidTrack.set_self]) (by simp [tr', MidTrack.set_self])
              (by simp [tr', MidTrack.set_self]) (by simp [tr', MidTrack.set_self])
              (by simp [tr', MidTrack.set_self]) (by simp [tr', MidTrack.set_self])
              (by simp [tr', MidTrack.set_self]) (by simp [tr', MidTrack.set_self])
              (by simp [tr', MidTrack.set_self]) (by simp [tr', MidTrack.set_self])
              (by simp [tr', MidTrack.set_self]) rfl _ _
        · rfl
      · simp [effU, tr', MidTrack.set_self]
      · have hEffB_j : effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId)
            (rotIdx κ j k sSide) = L.get τ := hEffB_old
        simp [hrot, hEffB_j, deltaVal, L]
    by_cases hlt : idx + 1 < numPairs κ
    · simp only [hlt, ↓reduceIte]
      exact congrArg (fun x => RecvOTPhase.stage1Delta x (idx + 1)) hDataEq
    · simp only [hlt, ↓reduceIte]; exact congrArg (fun x => RecvOTPhase.stage2Z x 0) hDataEq
  · rw [HComAndState.mk.injEq]; refine ⟨?_, rfl⟩
    rw [HCom2State.mk.injEq]; funext p
    by_cases hpr : p = 1 - sender
    · subst hpr
      simp only [r, Function.update_self, newBank, HComState.mk.injEq, true_and, and_true]
      funext l
      by_cases hl : l.all (· < cap κ) = true
      · simp only [hl, ↓reduceIte]
        rw [Function.update_of_ne (fun h => by
          rw [h] at hl; dsimp only [ld, j, k, sSide] at hLdNU; rw [hLdNU] at hl; cases hl)]
        simp only [real, realOf, realBank, hr, hl, ↓reduceIte]
      · simp only [r, hl, Bool.false_eq_true, ↓reduceIte, sim', ComOTSimState.setRecv,
          ComOTSimState.openSlot, ComOTSimState.setBank, Function.update_self]
        by_cases hEq : l = [bSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2
            !(d.cSBits idx ^^ d.cRBits idx), uSlot (cap κ) κ otId]
        · simp [hEq, ld, j, k, sSide]
        · rw [Function.update_of_ne hEq]
          dsimp only [ld, j, k, sSide]
          rw [Function.update_of_ne hEq]
          simp only [real, realOf, realBank, hr, hl, Bool.false_eq_true, ↓reduceIte]
    · simp [Function.update_of_ne hpr]

private theorem stage1Delta_main {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .stage1Delta d idx) (deltaVal : Bool)
    (τ : FullTape (otCap κ) κ) :
    let r := 1 - sender
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let hidx : idx < numPairs κ := by simpa [hph] using (hInv.recvSlot sender hr otId hot).idxBounds
    let hdec := decodePair_lt hidx
    let hrot : rotIdx κ j k sSide < numRots κ := rotIdx_lt hdec.1 hdec.2 sSide
    let L := lensB (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨rotIdx κ j k sSide, hrot⟩
    let ld := [bSlot (cap κ) κ otId j k sSide, uSlot (cap κ) κ otId]
    let mask : FullTape (otCap κ) κ → Bool := fun τ =>
      effU sender otId ideal (track sender otId) (getSlotTape τ sender otId)
    let sim' :=
      let s1 := sim.openSlot r ld deltaVal
      let d' : SimRecvData := { d with deltaBits := Function.update d.deltaBits idx deltaVal }
      let next :=
          if idx + 1 < numPairs κ then SimRecvPhase.stage1Delta d' (idx + 1) else .stage2Z d' 0
      s1.setRecv sender otId next
    let tr' := track.set sender otId
      { track sender otId with
        rOpenedDelta := idx + 1, rDelta := Function.update (track sender otId).rDelta idx deltaVal }
    let τ₂ := L.set τ (deltaVal ^^ mask τ)
    let real₂ := realOf C (cap κ) (otCap κ) κ sim ideal track τ₂
    let newPh := realRecvPhase C (cap κ) κ sender otId sim' ideal
      (tr' sender otId) (getSlotTape τ₂ sender otId)
    let newBank := { real₂.hcom.hcom.bank r with
      opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
        else (sim'.simHCom.hcom.bank r).opened l }
    realOf C (cap κ) (otCap κ) κ sim' ideal tr' τ =
      { real₂ with
        hyb := real₂.hyb.setRecv sender otId newPh
        hcom := { real₂.hcom with
          hcom := { bank := Function.update real₂.hcom.hcom.bank r newBank } } } := by
  intro r j k sSide hidx hdec hrot L ld mask sim' tr' τ₂ real₂ newPh newBank
  have hMaskIndep : ∀ τ₀ v, mask (L.set τ₀ v) = mask τ₀ := fun τ₀ v => by
    simp [mask, effU, L, lensB, getSlotTape, hot, updateSlotTape_self]
  have hEffB : ∀ s' ot' r',
      effB C κ s' ot' ideal (tr' s' ot') (getSlotTape τ s' ot') r' =
        effB C κ s' ot' ideal (track s' ot') (getSlotTape τ₂ s' ot') r' := fun s' ot' r' => by
    by_cases hso : s' = sender ∧ ot' = otId
    · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
      refine stage1Delta_effB_rel hInv hr hot hph deltaVal τ τ₂ r' (hMaskIndep τ _).symm ?_
        fun i hi => ?_
      · simp [τ₂, L, lensB, getSlotTape, hot, updateSlotTape_self, mask, j, k, sSide]
      · simp [τ₂, L, lensB, getSlotTape, hot, updateSlotTape_self, j, k, sSide,
          Function.update_of_ne hi]
    · have hl : getSlotTape τ₂ s' ot' = getSlotTape τ s' ot' := by
        dsimp only [τ₂, L, lensB]; exact getSlotTape_update_of_ne τ (by tauto) _
      dsimp only [tr']; rw [hl, MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
  have hEffU : ∀ s' ot',
      effU s' ot' ideal (tr' s' ot') (getSlotTape τ s' ot') =
        effU s' ot' ideal (track s' ot') (getSlotTape τ₂ s' ot') := fun s' ot' => by
    by_cases hso : s' = sender ∧ ot' = otId
    · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
      have h1 : effU sender otId ideal (tr' sender otId) (getSlotTape τ sender otId) = mask τ := by
        simp [mask, effU, tr', MidTrack.set_self]
      rw [h1]; exact (hMaskIndep τ _).symm
    · have hl : getSlotTape τ₂ s' ot' = getSlotTape τ s' ot' := by
        dsimp only [τ₂, L, lensB]; exact getSlotTape_update_of_ne τ (by tauto) _
      dsimp only [tr']; rw [hl, MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
  have hOther : ∀ s' ot',
      (getSlotTape τ s' ot').a = (getSlotTape τ₂ s' ot').a ∧
      (getSlotTape τ s' ot').cS = (getSlotTape τ₂ s' ot').cS := fun s' ot' => by
    by_cases hso : s' = sender ∧ ot' = otId
    · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'
      simp [τ₂, L, lensB, getSlotTape, hot, updateSlotTape_self]
    · have hl : getSlotTape τ₂ s' ot' = getSlotTape τ s' ot' := by
        dsimp only [τ₂, L, lensB]; exact getSlotTape_update_of_ne τ (by tauto) _
      rw [hl]; exact ⟨rfl, rfl⟩
  have hTrSend : ∀ s' ot',
      (tr' s' ot').sCS = (track s' ot').sCS ∧ (tr' s' ot').sCR = (track s' ot').sCR ∧
      (tr' s' ot').sDelta = (track s' ot').sDelta ∧ (tr' s' ot').sAlign0 = (track s' ot').sAlign0 ∧
      (tr' s' ot').sAlign1 = (track s' ot').sAlign1 ∧ (tr' s' ot').sDBit = (track s' ot').sDBit ∧
      (tr' s' ot').sE0 = (track s' ot').sE0 ∧ (tr' s' ot').sE1 = (track s' ot').sE1 ∧
      (tr' s' ot').sOpenedCoin = (track s' ot').sOpenedCoin ∧
      (tr' s' ot').sOpenedAlign = (track s' ot').sOpenedAlign ∧
      (tr' s' ot').sOpenedE = (track s' ot').sOpenedE ∧ (tr' s' ot').pivot = (track s' ot').pivot :=
    fun s' ot' => by
      by_cases hso : s' = sender ∧ ot' = otId
      · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'; simp [tr', MidTrack.set_self]
      · dsimp only [tr']; rw [MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSimBits : ∀ q,
      (sim'.simHCom.hcom.bank q).bits = (sim.simHCom.hcom.bank q).bits := fun q => by
    by_cases hqr : q = r <;> simp [sim', ComOTSimState.setRecv, ComOTSimState.openSlot,
      ComOTSimState.setBank, hqr]
  have hEffZ : ∀ s' ot',
      effZ C (cap κ) κ s' ot' sim' ideal (tr' s' ot') (getSlotTape τ s' ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot') := fun s' ot' =>
    effZ_congr_recv_open (hEffU s' ot')
      (by by_cases hso : s' = sender ∧ ot' = otId
          · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'; simp [tr', MidTrack.set_self]
          · dsimp only [tr']; rw [MidTrack.set_ne track sender s' otId ot' _ (not_and_or.mp hso)]
            exact ⟨rfl, rfl, rfl⟩)
      fun r' => effY_congr_recv_open (sim' := sim') (sim := sim) rfl (hSimBits (1 - s'))
        (hTrSend s' ot') (hOther s' ot').1 (fun _ _ _ => rfl) r' (hEffB s' ot' r')
  have hPhEq : realRecvPhase C (cap κ) κ sender otId sim' ideal
      (tr' sender otId) (getSlotTape τ sender otId) = newPh := by
    have hDv : (L.get τ₂ ^^ mask τ₂) = deltaVal := by
      simp only [τ₂, L.get_set, hMaskIndep τ _]
      cases deltaVal <;> cases mask τ <;> rfl
    have hB2 : ∀ r', effB C κ sender otId ideal (tr' sender otId) (getSlotTape τ sender otId) r' =
        effB C κ sender otId ideal (tr' sender otId) (getSlotTape τ₂ sender otId) r' := fun r' => by
      have hSame := stage1Delta_effB_same hInv hr hot hph τ₂ r'
      dsimp only at hSame
      rw [hEffB sender otId r', hSame]
      dsimp only [tr']
      rw [show (L.get τ₂ ^^ effU sender otId ideal (track sender otId)
        (getSlotTape τ₂ sender otId)) = deltaVal from hDv]
    have hY : ∀ r', effY C (cap κ) κ sender otId sim' ideal
        (tr' sender otId) (getSlotTape τ sender otId) r' =
        effY C (cap κ) κ sender otId sim' ideal
        (tr' sender otId) (getSlotTape τ₂ sender otId) r' := fun r' => by
      unfold effY; dsimp only; rw [hB2 r']; split_ifs
      · rfl
      · exact effA_congr_tapeA (hOther sender otId).1 _ _
    have hU_τ : effU sender otId ideal (tr' sender otId) (getSlotTape τ sender otId) =
        effU sender otId ideal (tr' sender otId) (getSlotTape τ₂ sender otId) := by
      have h1 : effU sender otId ideal (tr' sender otId) (getSlotTape τ sender otId) = mask τ := by
        simp [mask, effU, tr', MidTrack.set_self]
      have h2 : effU sender otId ideal (tr' sender otId) (getSlotTape τ₂ sender otId) =
          mask τ₂ := by
        simp [mask, effU, tr', MidTrack.set_self]
      rw [h1, h2]; exact (hMaskIndep τ _).symm
    have hZ_τ : effZ C (cap κ) κ sender otId sim' ideal
        (tr' sender otId) (getSlotTape τ sender otId) =
        effZ C (cap κ) κ sender otId sim' ideal
          (tr' sender otId) (getSlotTape τ₂ sender otId) :=
      funext fun j' => by
        unfold effZ effBlockY; dsimp only; rw [hU_τ]
        by_cases hj' : j' < majWidth κ
        · simp only [hj', ↓reduceIte]; exact congrArg (· ^^ _) (xorRange_congr fun k' _ => hY _)
        · simp only [hj', ↓reduceIte]
    have hmkR : ∀ d0 bc yc hu wc,
        realRecvData C (cap κ) κ sender otId sim' ideal (tr' sender otId)
            (getSlotTape τ sender otId) d0 bc yc hu wc =
          realRecvData C (cap κ) κ sender otId sim' ideal (tr' sender otId)
            (getSlotTape τ₂ sender otId) d0 bc yc hu wc := fun d0 bc yc hu wc => by
      unfold realRecvData effWire; simp only [hB2, hY, hU_τ, hZ_τ]
    unfold newPh realRecvPhase; simp only [hmkR]
  rw [← hPhEq]
  exact realOf_recv_open_phase (sim := sim) (sim' := sim') (ideal := ideal)
    (ideal' := ideal) (track := track) (track' := tr') hr rfl rfl rfl rfl
    (fun s' ot' hne => setRecv_ne _ sender s' otId ot' _ hne)
    (fun q hqr => by
      simp [r, sim', ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank,
        Function.update_of_ne hqr])
    (by simp [r, sim', ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank])
    rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun s' ot' hne => MidTrack.set_ne track sender s' otId ot' _ hne)
    (hTrSend sender otId) τ τ₂ hEffB hEffU hEffZ hOther

private theorem midKernel_recvStep_stage1Delta {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .stage1Delta d idx) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let deltaVal ← ProbOracleComp.sample unifBool
      let s1 := sim.openSlot (1 - sender) [bSlot (cap κ) κ otId j k sSide, uSlot (cap κ) κ otId]
        deltaVal
      let d' : SimRecvData := { d with deltaBits := Function.update d.deltaBits idx deltaVal }
      let next :=
          if idx + 1 < numPairs κ then SimRecvPhase.stage1Delta d' (idx + 1) else .stage2Z d' 0
      return (.ack, s1.setRecv sender otId next)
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
  intro j k sSide simComp
  let r := 1 - sender
  have hidx : idx < numPairs κ := by simpa [hph] using (hInv.recvSlot sender hr otId hot).idxBounds
  have hdec := decodePair_lt hidx
  have hrot : rotIdx κ j k sSide < numRots κ := rotIdx_lt hdec.1 hdec.2 sSide
  let L := lensB (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨rotIdx κ j k sSide, hrot⟩
  let ld := [bSlot (cap κ) κ otId j k sSide, uSlot (cap κ) κ otId]
  let mask : FullTape (otCap κ) κ → Bool := fun τ =>
    effU sender otId ideal (track sender otId) (getSlotTape τ sender otId)
  have hMaskIndep : ∀ τ v, mask (L.set τ v) = mask τ := fun τ v => by
    simp [mask, effU, L, lensB, getSlotTape, hot, updateSlotTape_self]
  let simOf : Bool → ComOTSimState := fun deltaVal =>
    let s1 := sim.openSlot r ld deltaVal
    let d' : SimRecvData := { d with deltaBits := Function.update d.deltaBits idx deltaVal }
    let next :=
        if idx + 1 < numPairs κ then SimRecvPhase.stage1Delta d' (idx + 1) else .stage2Z d' 0
    s1.setRecv sender otId next
  let trOf : Bool → MidTrack := fun deltaVal =>
    track.set sender otId
      { track sender otId with
        rOpenedDelta := idx + 1, rDelta := Function.update (track sender otId).rDelta idx deltaVal }
  have hTrEq : ∀ deltaVal,
      updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId)))
        sim (simOf deltaVal) track = trOf deltaVal := fun deltaVal => by
    simp [updateTrack, hr, hot, updateTrackRecvStep, hph, simOf, trOf, r, ComOTSimState.setRecv,
      ComOTSimState.openSlot, ComOTSimState.setBank, ld, j, k, sSide]
  rw [recvStep_unifBool_rhs simOf trOf hTrEq]
  let F : Bool → FullTape (otCap κ) κ → _ :=
    fun deltaVal τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let newPh := realRecvPhase C (cap κ) κ sender otId (simOf deltaVal) ideal
        (trOf deltaVal sender otId) (getSlotTape τ sender otId)
      let newBank := { real.hcom.hcom.bank r with
        opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
          else ((simOf deltaVal).simHCom.hcom.bank r).opened l }
      ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C
          { real with
            hyb := real.hyb.setRecv sender otId newPh
            hcom := { real.hcom with
              hcom := { bank := Function.update real.hcom.hcom.bank r newBank } } })
  calc (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind _
      = (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ => F (L.get τ ^^ mask τ) τ := by
        rw [← PMF.bind_pure_comp]
        exact congrArg (PMF.bind _ ·) (funext fun τ => stage1Delta_step hInv hr hot hph τ)
    _ = unifBool.eval.bind fun deltaVal =>
          (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
            F deltaVal (L.set τ (deltaVal ^^ mask τ)) :=
        L.uniform_bind_xor_set mask hMaskIndep F
    _ = unifBool.eval.bind fun deltaVal =>
          (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
            ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C
                (realOf C (cap κ) (otCap κ) κ (simOf deltaVal) ideal (trOf deltaVal) τ)) :=
        congrArg (unifBool.eval.bind ·) (funext fun deltaVal =>
          congrArg (PMF.map · _) (funext fun τ =>
            congrArg (fun s => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C s)) (stage1Delta_main hInv hr hot hph deltaVal τ).symm))

end Cslib.Crypto.Protocols.UC
