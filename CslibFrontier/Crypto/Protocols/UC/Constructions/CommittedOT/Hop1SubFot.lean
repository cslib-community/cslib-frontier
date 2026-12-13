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
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantFrame
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSub
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Base
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Party
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SubHCom

/-!
# Hop 1 (`comOTProtocol` ↔ `midMachine`): Dynamic `fot Bool` Subroutine & Non-Outer Intertwining

Proves exact `0`-error single-step `midKernel` intertwining on dynamic `fot Bool` subroutine queries
(slots `1` and `2`), and combines all non-outer cases into `midKernel_step_nonOuter`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

private theorem realFotEntry_getD_meta {C : Finset (Fin 2)} {c oc κ : ℕ} {sim : ComOTSimState}
    {ideal : ComOTState} {track : MidTrack} {τ : FullTape oc κ} (dir : Fin 2) (sid : ComOTSid) :
    let st := (sim.simFOT dir sid).getD {}
    let rst := (realFotEntry C c oc κ sim ideal track τ dir sid).getD {}
    rst.senderMsgs.isSome = st.senderMsgs.isSome ∧
    rst.receiverChoice.isSome = st.receiverChoice.isSome ∧
    rst.delivered = st.delivered ∧
    rst.aborted = st.aborted ∧
    rst.status = st.status := by
  unfold realFotEntry
  cases h : sim.simFOT dir sid with
  | none => simp [OTState.status]
  | some st =>
    simp only [Option.getD_some, Option.map_some]
    by_cases hRng : (decide (sid.otId < oc) && decide (sid.block < majWidth κ) &&
        decide (sid.idx < privRep κ)) = true
    · simp only [hRng, ↓reduceIte]
      have hSM : (if dir ∈ C then st.senderMsgs else st.senderMsgs.map fun _ =>
          ⟨effA C c κ dir sid.otId sim ideal (track dir sid.otId) (getSlotTape τ dir sid.otId)
            (rotIdx κ sid.block sid.idx sid.side) false,
           effA C c κ dir sid.otId sim ideal (track dir sid.otId) (getSlotTape τ dir sid.otId)
            (rotIdx κ sid.block sid.idx sid.side) true⟩).isSome = st.senderMsgs.isSome := by
        by_cases hd : dir ∈ C <;> simp [hd]
      have hRC : (if (1 - dir) ∈ C then st.receiverChoice else st.receiverChoice.map fun _ =>
          effB C κ dir sid.otId ideal (track dir sid.otId) (getSlotTape τ dir sid.otId)
            (rotIdx κ sid.block sid.idx sid.side)).isSome = st.receiverChoice.isSome := by
        by_cases hr : (1 - dir) ∈ C <;> simp [hr]
      refine ⟨hSM, hRC, trivial, trivial, ?_⟩
      unfold OTState.status; dsimp only; rw [hSM, hRC]
    · simp only [hRng, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩

private theorem realOf_setFOT_corruptSend_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {dir : Fin 2} (hdir : dir ∈ C)
    (sid : ComOTSid) (msgs : OTMessages Bool)
    (hNone : ((sim.simFOT dir sid).getD {}).senderMsgs = none) (τ : FullTape (otCap κ) κ) :
    let st := (sim.simFOT dir sid).getD {}
    let st' := { st with senderMsgs := some msgs }
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let rst := (real.fot dir sid).getD {}
    realOf C (cap κ) (otCap κ) κ (sim.setFOT dir sid st') ideal track τ =
      { real with
        fot := Function.update real.fot dir
          (Function.update (real.fot dir) sid (some { rst with senderMsgs := some msgs })) } := by
  intro st st' real rst
  have hFOT_ne : ∀ d' sid', d' ≠ dir ∨ sid' ≠ sid →
      (sim.setFOT dir sid st').simFOT d' sid' = sim.simFOT d' sid' := fun d' sid' hne => by
    dsimp only [ComOTSimState.setFOT]; exact update₂_of_ne sim.simFOT dir d' sid sid' _ hne
  have hYEq : ∀ s ot r, (1 - s) ∉ C → ot < otCap κ →
      (∀ (h1 : s = dir) (h2 : ot = sid.otId),
        ((sim.simFOT dir ⟨ot, (decodeRot κ r).block, (decodeRot κ r).idx,
          (decodeRot κ r).side⟩).getD {}).senderMsgs.isSome = true) →
      effY C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot) (getSlotTape τ s ot) r =
        effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r := by
    intro s ot r _ _ hSome
    unfold effY; dsimp only; split_ifs with hsC
    · by_cases hEq : s = dir ∧
          (⟨ot, (decodeRot κ r).block, (decodeRot κ r).idx, (decodeRot κ r).side⟩ : ComOTSid) = sid
      · exfalso; rcases hEq with ⟨rfl, hSid⟩
        have hot : ot = sid.otId := congrArg ComOTSid.otId hSid
        have hS := hSome rfl hot; rw [hSid, hNone] at hS; cases hS
      · rw [hFOT_ne s _ (not_and_or.mp hEq)]
    · rfl
  have hZAll : ∀ s ot, (1 - s) ∉ C → ot < otCap κ →
      (∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
        ((sim.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs.isSome = true) →
      effZ C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot) (getSlotTape τ s ot) =
        effZ C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) := by
    intro s ot hr hot hAll
    funext j; unfold effZ effBlockY; dsimp only
    by_cases hj : j < majWidth κ
    · simp only [hj, ↓reduceIte]; congr 1
      refine xorRange_congr fun k hk => ?_
      refine hYEq s ot _ hr hot fun h1 _ => ?_
      subst h1; rw [decodeRot_rotIdx hk]
      exact hAll j hj k hk _
    · simp only [hj, ↓reduceIte]
  have hWireAll : ∀ s ot, (1 - s) ∉ C → ot < otCap κ →
      (∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
        ((sim.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs.isSome = true) →
      ∀ w, effWire C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot)
          (getSlotTape τ s ot) w =
        effWire C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) w :=
    fun s ot hr hot hAll w => by unfold effWire; rw [hZAll s ot hr hot hAll]
  dsimp only [real, rst, realOf]
  rw [RealFlatState.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [ComOTHybridState.mk.injEq]
    refine ⟨rfl, rfl, rfl, rfl, rfl, funext fun s => funext fun ot => ?_⟩
    have hSR : (sim.setFOT dir sid st').simRecv = sim.simRecv := rfl
    unfold realRecvPhase; simp only [hSR]; by_cases hr : (1 - s) ∈ C
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      by_cases hot : ot < otCap κ
      · have hR := hInv.recvSlot s hr ot hot
        have hStAll : 3 ≤ (sim.simRecv s ot).stage → sim.simRecv s ot ≠ .aborted →
            ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
              ((sim.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs.isSome = true :=
          fun h3 hne j hj k hk side => by
            refine (hR.afterRotRecv j hj k hk side (Or.inl ?_)).2.2
            cases hph : sim.simRecv s ot with
            | rotRecv _ _ => simp [hph, SimRecvPhase.stage] at h3
            | _ => rw [hph] at h3 hne; exact ⟨h3, hne⟩
        cases hph : sim.simRecv s ot with
        | idle => cases (ideal.otSlots s ot).recvSub <;> rfl
        | done _ _ _ | aborted => rfl
        | rotChoose _ _ => rfl
        | rotRecv d idx =>
          have hidx : idx < numRots κ := by simpa [hph] using hR.idxBounds
          simp only [RecvOTPhase.rotRecv.injEq, and_true]; unfold realRecvData
          simp only [RecvOTData.mk.injEq, Nat.not_lt_zero, Bool.false_eq_true, ↓reduceIte,
            true_and, and_true]; funext r; split_ifs with hrlt
          · refine hYEq s ot r hr hot fun h1 _ => ?_
            have hd := decodeRot_lt (lt_trans hrlt hidx)
            have hrot : rotIdx κ (decodeRot κ r).block (decodeRot κ r).idx
                (decodeRot κ r).side = r := rotIdx_decodeRot κ r
            simpa [h1, hph, hrot] using
              (hR.afterRotRecv _ hd.1 _ hd.2 _ (Or.inl (by simpa [hph, hrot] using hrlt))).2.2
          · rfl
        | waitCoinS d _ | coinSend d _ | auditStep d _ | stage1Init d | stage1Delta d _ =>
          have hAll := hStAll (by simp [hph, SimRecvPhase.stage]) (by simp [hph])
          have hYAll : ∀ r < numRots κ,
              effY C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot)
                (getSlotTape τ s ot) r =
              effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r :=
            fun r hrlt => hYEq s ot r hr hot fun h1 _ => by
              have hd := decodeRot_lt hrlt; exact h1 ▸ hAll _ hd.1 _ hd.2 _
          have hEqD : ∀ hu,
              realRecvData C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot)
                (getSlotTape τ s ot) d (numRots κ) (numRots κ) hu 0 =
              realRecvData C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot)
                d (numRots κ) (numRots κ) hu 0 := fun hu => by
            unfold realRecvData; congr 1; funext r
            split_ifs with h <;> [exact hYAll r h; rfl]
          first | exact congrArg (fun x => RecvOTPhase.waitCoinS x _) (hEqD _)
                | exact congrArg (fun x => RecvOTPhase.coinSend x _) (hEqD _)
                | exact congrArg (fun x => RecvOTPhase.auditStep x _) (hEqD _)
                | exact congrArg RecvOTPhase.stage1Init (hEqD _)
                | exact congrArg (fun x => RecvOTPhase.stage1Delta x _) (hEqD _)
        | stage2Z d _ | stage2Circ d _ | stage6OpenD d | stage6Finish d =>
          have hAll := hStAll (by simp [hph, SimRecvPhase.stage]) (by simp [hph])
          have hYAll : ∀ r < numRots κ,
              effY C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot)
                (getSlotTape τ s ot) r =
              effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r :=
            fun r hrlt => hYEq s ot r hr hot fun h1 _ => by
              have hd := decodeRot_lt hrlt; exact h1 ▸ hAll _ hd.1 _ hd.2 _
          have hW := hWireAll s ot hr hot hAll
          have hEqD : ∀ wc,
              realRecvData C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot)
                (getSlotTape τ s ot) d (numRots κ) (numRots κ) true wc =
              realRecvData C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot)
                d (numRots κ) (numRots κ) true wc := fun wc => by
            unfold realRecvData; congr 1
            · funext r; split_ifs with h <;> [exact hYAll r h; rfl]
            · funext w; split_ifs with h <;> [exact hW w; rfl]
          first | exact congrArg (fun x => RecvOTPhase.stage2Z x _) (hEqD _)
                | exact congrArg (fun x => RecvOTPhase.stage2Circ x _) (hEqD _)
                | exact congrArg RecvOTPhase.stage6OpenD (hEqD _)
                | exact congrArg RecvOTPhase.stage6Finish (hEqD _)
      · have ho := hInv.outOfRangeIdle s ot (by omega); simp [ho.2.1, ho.2.2.2.2.1]
  · rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
    refine ⟨funext fun p => ?_, rfl⟩
    unfold realBank; dsimp only [ComOTSimState.setFOT]; by_cases hpC : p ∈ C
    · simp [hpC]
    · simp only [hpC, ↓reduceIte, HComState.mk.injEq, true_and, and_true]
      funext id; by_cases hid : id < cap κ
      · simp [hid]
      · simp only [hid, ↓reduceIte]
        cases hBit : (sim.simHCom.hcom.bank p).bits id
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
          have hlt := (hInv.bankRel p).simBitsLt id (by simp [hBit])
          have hot := slotOTId_lt_of_lt (by omega) hlt
          have hpos : 0 < comOTStride κ := by unfold comOTStride; omega
          have hoff : slotOff (cap κ) κ id < comOTStride κ := Nat.mod_lt _ hpos
          have hidEq : id = otBase (cap κ) κ (slotOTId (cap κ) κ id) + slotOff (cap κ) κ id := by
            unfold otBase slotOTId slotOff
            have hdm := Nat.div_add_mod (id - cap κ) (comOTStride κ)
            rw [Nat.mul_comm] at hdm; omega
          have hR := hInv.recvSlot (1 - p) (by rwa [fin2_sub_self]) (slotOTId (cap κ) κ id) hot
          unfold effScratchBit effScratchOff; dsimp only
          split_ifs with h1 h2 h3 h4 h5 h6
          · rfl
          · rfl
          · rfl
          · refine hYEq (1 - p) (slotOTId (cap κ) κ id) _ (by rwa [fin2_sub_self]) hot fun hDir _ =>
              ?_
            have hrlt : (slotOff (cap κ) κ id - 5 * numPairs κ) / 2 < numRots κ := by
              unfold numRots; omega
            have hdec := decodeRot_lt hrlt
            have hyEq : ySlot (cap κ) κ (slotOTId (cap κ) κ id)
                (decodeRot κ ((slotOff (cap κ) κ id - 5 * numPairs κ) / 2)).block
                (decodeRot κ ((slotOff (cap κ) κ id - 5 * numPairs κ) / 2)).idx
                (decodeRot κ ((slotOff (cap κ) κ id - 5 * numPairs κ) / 2)).side = id := by
              unfold ySlot; rw [rotIdx_decodeRot]; omega
            have hS := hR.recvScratchHasSender.1 _ hdec.1 _ hdec.2 _
              (by rw [fin2_sub_self, hyEq, hBit]; rfl)
            rwa [hDir] at hS
          · rfl
          · have hAll := hR.recvScratchHasSender.2 ⟨slotOff (cap κ) κ id, by omega, hoff, by
              rw [fin2_sub_self, ← hidEq, hBit]; rfl⟩
            exact congrFun (hZAll (1 - p) _ (by rwa [fin2_sub_self]) hot hAll) _
          · have hAll := hR.recvScratchHasSender.2 ⟨slotOff (cap κ) κ id, by omega, hoff, by
              rw [fin2_sub_self, ← hidEq, hBit]; rfl⟩
            exact hWireAll (1 - p) _ (by rwa [fin2_sub_self]) hot hAll _
  · funext d' sid'
    by_cases hEq : d' = dir ∧ sid' = sid
    · rcases hEq with ⟨rfl, rfl⟩
      simp only [Function.update_self, realFotEntry, ComOTSimState.setFOT, Option.map_some,
        Option.some.injEq, st', st]
      cases hOld : sim.simFOT d' sid' with
      | none =>
        simp only [Option.map_none, Option.getD_none, hdir, ↓reduceIte]
        split_ifs <;> simp
      | some old =>
        simp only [Option.map_some, Option.getD_some, hdir, ↓reduceIte]
        split_ifs <;> simp
    · have hne : d' ≠ dir ∨ sid' ≠ sid := not_and_or.mp hEq
      have hUpd : Function.update (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ) dir
          (Function.update (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir) sid
            (some { rst with senderMsgs := some msgs }))
          d' sid' = realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ d' sid' :=
        update₂_of_ne _ dir d' sid sid' _ hne
      dsimp only [rst, real, realOf] at hUpd
      have hA : ∀ s ot r b,
          effA C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot) (getSlotTape τ s ot) r
            b =
            effA C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r b :=
        fun _ _ => effA_congr rfl (fun _ => rfl) (fun _ _ => rfl) rfl
      rw [hUpd]; unfold realFotEntry; rw [hFOT_ne d' sid' hne]; simp only [hA]

private theorem realOf_setFOT_sameMsgs_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (dir : Fin 2) (sid : ComOTSid) (st' : OTState Bool)
    (hSM : dir ∈ C → st'.senderMsgs = ((sim.simFOT dir sid).getD {}).senderMsgs)
    (τ : FullTape (otCap κ) κ) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    realOf C (cap κ) (otCap κ) κ (sim.setFOT dir sid st') ideal track τ =
      { real with
        fot := Function.update real.fot dir
          (Function.update (real.fot dir) sid
            (realFotEntry C (cap κ) (otCap κ) κ (sim.setFOT dir sid st') ideal track τ dir
              sid)) } := by
  intro real
  have hFOT_ne : ∀ d' sid', d' ≠ dir ∨ sid' ≠ sid →
      (sim.setFOT dir sid st').simFOT d' sid' = sim.simFOT d' sid' := fun d' sid' hne => by
    dsimp only [ComOTSimState.setFOT]; exact update₂_of_ne sim.simFOT dir d' sid sid' _ hne
  have hSM_all : ∀ d' sid', d' ∈ C →
      (((sim.setFOT dir sid st').simFOT d' sid').getD {}).senderMsgs =
        ((sim.simFOT d' sid').getD {}).senderMsgs := fun d' sid' hd' => by
    by_cases hEq : d' = dir ∧ sid' = sid
    · rcases hEq with ⟨rfl, rfl⟩
      simp only [ComOTSimState.setFOT, Function.update_self, Option.getD_some]; exact hSM hd'
    · rw [hFOT_ne d' sid' (not_and_or.mp hEq)]
  have hY : ∀ s ot r, effY C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot)
        (getSlotTape τ s ot) r =
      effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r := fun s ot r => by
    unfold effY; dsimp only; split_ifs with hsC
    · rw [hSM_all s _ hsC]
    · rfl
  have hZ : ∀ s ot, effZ C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot)
        (getSlotTape τ s ot) =
      effZ C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) := fun s ot =>
    funext fun j => by
      unfold effZ effBlockY; dsimp only
      by_cases hj : j < majWidth κ
      · simp only [hj, ↓reduceIte]
        rw [xorRange_congr fun k _ => hY s ot _]
      · simp only [hj, ↓reduceIte]
  dsimp only [real, realOf]
  rw [RealFlatState.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [ComOTHybridState.mk.injEq]
    refine ⟨rfl, rfl, rfl, rfl, rfl, funext fun s => funext fun ot => ?_⟩
    have hSR : (sim.setFOT dir sid st').simRecv = sim.simRecv := rfl
    unfold realRecvPhase realRecvData effWire; simp only [hSR, hY, hZ]
  · rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
    refine ⟨funext fun p => ?_, rfl⟩
    unfold realBank; dsimp only [ComOTSimState.setFOT]; by_cases hpC : p ∈ C
    · simp [hpC]
    · simp only [hpC, ↓reduceIte, HComState.mk.injEq, true_and, and_true]
      funext id; by_cases hid : id < cap κ
      · simp [hid]
      · simp only [hid, ↓reduceIte]
        cases (sim.simHCom.hcom.bank p).bits id
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
          exact effScratchBit_congr hpC (fun _ _ _ _ => rfl) (fun sid' hs _ => hSM_all _ sid' hs)
            (fun _ => rfl) rfl
  · funext d' sid'
    by_cases hEq : d' = dir ∧ sid' = sid
    · rcases hEq with ⟨rfl, rfl⟩; simp
    · have hne : d' ≠ dir ∨ sid' ≠ sid := not_and_or.mp hEq
      have hUpd : Function.update (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ) dir
          (Function.update (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir) sid
            (realFotEntry C (cap κ) (otCap κ) κ (sim.setFOT dir sid st') ideal track τ dir sid))
          d' sid' = realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ d' sid' :=
        update₂_of_ne _ dir d' sid sid' _ hne
      have hA : ∀ s ot r b,
          effA C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot) (getSlotTape τ s ot) r
            b =
            effA C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r b :=
        fun _ _ => effA_congr rfl (fun _ => rfl) (fun _ _ => rfl) rfl
      rw [hUpd]; unfold realFotEntry; rw [hFOT_ne d' sid' hne]; simp only [hA]

private theorem realFotEntry_setFOT_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {τ : FullTape (otCap κ) κ}
    (dir : Fin 2) (sid : ComOTSid) (st' : OTState Bool)
    (hSM_c : dir ∈ C → st'.senderMsgs = ((sim.simFOT dir sid).getD {}).senderMsgs)
    (hSM_h : dir ∉ C → st'.senderMsgs.isSome = ((sim.simFOT dir sid).getD {}).senderMsgs.isSome)
    (hRC_h : (1 - dir) ∉ C →
      st'.receiverChoice.isSome = ((sim.simFOT dir sid).getD {}).receiverChoice.isSome) :
    let rst := (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir sid).getD {}
    realFotEntry C (cap κ) (otCap κ) κ (sim.setFOT dir sid st') ideal track τ dir sid =
      some { rst with
        receiverChoice := if (1 - dir) ∈ C then st'.receiverChoice else rst.receiverChoice
        delivered := st'.delivered
        aborted := st'.aborted } := by
  intro rst
  have hMapEq : ∀ {α β : Type} (o₁ o₂ : Option α) (f : β), o₁.isSome = o₂.isSome →
      o₁.map (fun _ => f) = o₂.map (fun _ => f) := by
    intro _ _ o₁ o₂ f h; cases o₁ <;> cases o₂ <;> simp at h ⊢
  simp only [realFotEntry, ComOTSimState.setFOT, Function.update_self, Option.map_some,
    Option.some.injEq]
  by_cases hRng : (decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
      decide (sid.idx < privRep κ)) = true
  · simp only [hRng, ↓reduceIte]
    cases hOld : sim.simFOT dir sid with
    | none =>
      simp only [hOld, Option.getD_none, Option.isSome_none] at hSM_c hSM_h hRC_h
      simp only [rst, realFotEntry, hOld, Option.map_none, Option.getD_none, OTState.mk.injEq,
        and_true]
      refine ⟨?_, ?_⟩
      · by_cases hd : dir ∈ C
        · simp [hd, hSM_c hd]
        · simp only [hd, ↓reduceIte]
          cases hN : st'.senderMsgs
          · rfl
          · have := hSM_h hd; rw [hN] at this; cases this
      · by_cases hr : (1 - dir) ∈ C
        · simp [hr]
        · simp only [hr, ↓reduceIte]
          cases hN : st'.receiverChoice
          · rfl
          · have := hRC_h hr; rw [hN] at this; cases this
    | some old =>
      simp only [hOld, Option.getD_some] at hSM_c hSM_h hRC_h
      simp only [rst, realFotEntry, hOld, Option.map_some, Option.getD_some, hRng, ↓reduceIte,
        OTState.mk.injEq, and_true]
      refine ⟨?_, ?_⟩
      · by_cases hd : dir ∈ C
        · simp [hd, hSM_c hd]
        · simp only [hd, ↓reduceIte]; exact hMapEq _ _ _ (hSM_h hd)
      · by_cases hr : (1 - dir) ∈ C
        · simp [hr]
        · simp only [hr, ↓reduceIte]; exact hMapEq _ _ _ (hRC_h hr)
  · have hRngF : (decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
        decide (sid.idx < privRep κ)) = false := Bool.eq_false_iff.mpr hRng
    have hOut : ¬(sid.otId < otCap κ ∧ sid.block < majWidth κ ∧ sid.idx < privRep κ) := by
      intro ⟨h1, h2, h3⟩; apply hRng; simp [h1, h2, h3]
    simp only [hRngF, Bool.false_eq_true, ↓reduceIte]
    cases hOld : sim.simFOT dir sid with
    | none =>
      simp only [hOld, Option.getD_none, Option.isSome_none] at hSM_c hSM_h hRC_h
      cases st' with
      | mk sm rc del ab =>
        simp only [rst, realFotEntry, hOld, Option.map_none, Option.getD_none, OTState.mk.injEq,
          and_true]
        refine ⟨?_, ?_⟩
        · by_cases hd : dir ∈ C
          · exact hSM_c hd
          · cases hN : sm
            · rfl
            · have := hSM_h hd; simp [hN] at this
        · by_cases hr : (1 - dir) ∈ C
          · simp [hr]
          · simp only [hr, ↓reduceIte]
            cases hN : rc
            · rfl
            · have := hRC_h hr; simp [hN] at this
    | some old =>
      simp only [hOld, Option.getD_some] at hSM_c hSM_h hRC_h
      cases st' with
      | mk sm rc del ab =>
        simp only [rst, realFotEntry, hOld, Option.map_some, Option.getD_some, hRngF,
          Bool.false_eq_true, ↓reduceIte, OTState.mk.injEq, and_true]
        refine ⟨?_, ?_⟩
        · by_cases hd : dir ∈ C
          · exact hSM_c hd
          · have hOldN := hInv.fotRel.honestSenderOutOfRange dir hd sid hOut
            simp only [hOld, Option.getD_some] at hOldN
            have h2N := hSM_h hd
            rw [hOldN] at h2N
            cases h2 : sm <;> simp [hOldN, h2] at h2N ⊢
        · by_cases hr : (1 - dir) ∈ C
          · simp [hr]
          · simp only [hr, ↓reduceIte]
            have hOldN := hInv.fotRel.honestRecvOutOfRange dir hr sid hOut
            simp only [hOld, Option.getD_some] at hOldN
            have h2N := hRC_h hr
            rw [hOldN] at h2N
            cases h2 : rc <;> simp [hOldN, h2] at h2N ⊢

private theorem realOf_setFOT_meta_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (dir : Fin 2) (sid : ComOTSid)
    (st' : OTState Bool)
    (hSM_c : dir ∈ C → st'.senderMsgs = ((sim.simFOT dir sid).getD {}).senderMsgs)
    (hSM_h : dir ∉ C → st'.senderMsgs.isSome = ((sim.simFOT dir sid).getD {}).senderMsgs.isSome)
    (hRC_h : (1 - dir) ∉ C →
      st'.receiverChoice.isSome = ((sim.simFOT dir sid).getD {}).receiverChoice.isSome)
    (τ : FullTape (otCap κ) κ) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let rst := (real.fot dir sid).getD {}
    realOf C (cap κ) (otCap κ) κ (sim.setFOT dir sid st') ideal track τ =
      { real with
        fot := Function.update real.fot dir
          (Function.update (real.fot dir) sid
            (some { rst with
              receiverChoice := if (1 - dir) ∈ C then st'.receiverChoice else rst.receiverChoice
              delivered := st'.delivered
              aborted := st'.aborted })) } := by
  intro real rst
  have hSame := realOf_setFOT_sameMsgs_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
    (sim := sim) (ideal := ideal) (track := track) dir sid st' hSM_c τ
  have hEnt := realFotEntry_setFOT_eq hInv (τ := τ) dir sid st' hSM_c hSM_h hRC_h
  rw [hEnt] at hSame; exact hSame

private theorem realOf_setFOT_keep_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (dir : Fin 2) (sid : ComOTSid)
    (τ : FullTape (otCap κ) κ) :
    let st := (sim.simFOT dir sid).getD {}
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let rst := (real.fot dir sid).getD {}
    realOf C (cap κ) (otCap κ) κ (sim.setFOT dir sid st) ideal track τ =
      { real with
        fot := Function.update real.fot dir (Function.update (real.fot dir) sid (some rst)) } := by
  intro st real rst
  have h := realOf_setFOT_meta_eq hInv dir sid st (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) τ
  have hRst : { rst with
      receiverChoice := if (1 - dir) ∈ C then st.receiverChoice else rst.receiverChoice
      delivered := st.delivered
      aborted := st.aborted } = rst := by
    cases hOld : sim.simFOT dir sid with
    | none =>
      simp only [rst, real, realOf, realFotEntry, st, hOld, Option.map_none, Option.getD_none]
      split_ifs <;> rfl
    | some old =>
      simp only [rst, real, realOf, realFotEntry, st, hOld, Option.map_some, Option.getD_some]
      split_ifs <;> rfl
  dsimp only at h; rw [hRst] at h; exact h

private theorem midKernel_step_sub_fot_corruptQuery {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (dir : Fin 2) (hCorR : (1 - dir) ∈ C)
    (sid : ComOTSid) (τ : FullTape (otCap κ) κ) :
    let st := (sim.simFOT dir sid).getD {}
    let rst := (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir sid).getD {}
    rst.receiverOutput = st.receiverOutput := by
  intro st rst
  obtain ⟨hSM, hRC, hDel, hAb, _⟩ := realFotEntry_getD_meta (C := C) (c := cap κ) (oc := otCap κ)
    (κ := κ) (sim := sim) (ideal := ideal) (track := track) (τ := τ) dir sid
  dsimp only [OTState.receiverOutput]; rw [hDel, hAb]
  cases hA : st.aborted with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hD : st.delivered with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hSMs, hRCs⟩ := hInv.fotRel.delHasBoth dir sid hD
      obtain ⟨msgs, hMsgs⟩ := Option.isSome_iff_exists.mp hSMs
      obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hRCs
      have hSimSome : ∃ s0, sim.simFOT dir sid = some s0 := by
        cases h : sim.simFOT dir sid with
        | none => simp [st, h] at hD
        | some s0 => exact ⟨s0, rfl⟩
      obtain ⟨s0, hs0⟩ := hSimSome
      have hs0Eq : s0 = st := by simp [st, hs0]
      subst hs0Eq
      dsimp only [rst, realFotEntry]; rw [hs0, Option.map_some, Option.getD_some]
      by_cases hRng : (decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
          decide (sid.idx < privRep κ)) = true
      · simp only [hRng, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng
        obtain ⟨⟨hot, hj⟩, hk⟩ := hRng
        by_cases hdir : dir ∈ C
        · simp [hdir, hCorR]
        · change st.senderMsgs = some msgs at hMsgs
          change st.receiverChoice = some β at hβ
          simp only [hdir, ↓reduceIte, hCorR, hMsgs, hβ, Option.map_some]
          have hAB := hInv.fotRel.corruptRecvDeliveredABit dir hdir hCorR sid hot hj hk msgs β
            hD hMsgs hβ
          have hEff := effA_eq_rawA_of_corruptRecv_choice hInv hdir hCorR hot hj hk
            (by simpa [st] using hβ) (getSlotTape τ dir sid.otId)
          have hRaw : rawA sim κ dir sid.otId (getSlotTape τ dir sid.otId)
              (rotIdx κ sid.block sid.idx sid.side) β = msgs.select β := by
            unfold rawA; rw [hAB]
          cases β <;>
            simpa [OTMessages.select, hRaw] using
              congrArg (fun b => some (OTOutput.delivered b)) hEff
      · have hRngF : (decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
            decide (sid.idx < privRep κ)) = false := Bool.eq_false_iff.mpr hRng
        simp only [hRngF, Bool.false_eq_true, ↓reduceIte]

private theorem midKernel_step_sub_fot_dir (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (dir : Fin 2)
    (sq : RoutedNetQ 2 (SubSessionInput ComOTSid (OTInput Bool))
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
    (sim : ComOTSimState) (ideal : ComOTState) (track : MidTrack)
    (hInv : GoodInv C cap otCap κ sim ideal track) :
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let res := dynFotPureNet C dir sq (real.fot dir)
      PMF.pure (res.1, packReal cap otCap κ C
        { real with fot := Function.update real.fot dir res.2 })) =
    (ProbOracleComp.runWith (idealPureOracle C)
        (simHandleFotSub C (otCap κ) κ dir sq sim) ideal).bind fun ((r, sim'), ideal') =>
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        (r, packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track τ)) := by
  have hDet : ∀ (r : _) (sim' : ComOTSimState),
      ProbOracleComp.runWith (idealPureOracle C)
          (simHandleFotSub C (otCap κ) κ dir sq sim) ideal = PMF.pure ((r, sim'), ideal) →
      (∀ τ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        let res := dynFotPureNet C dir sq (real.fot dir)
        res.1 = r ∧ { real with fot := Function.update real.fot dir res.2 } =
          realOf C (cap κ) (otCap κ) κ sim' ideal track τ) →
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        let res := dynFotPureNet C dir sq (real.fot dir)
        PMF.pure (res.1, packReal cap otCap κ C
          { real with fot := Function.update real.fot dir res.2 })) =
      (ProbOracleComp.runWith (idealPureOracle C)
          (simHandleFotSub C (otCap κ) κ dir sq sim) ideal).bind fun ((r, sim'), ideal') =>
        (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          (r, packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track τ)) := by
    intro r sim' hRun hPt
    rw [hRun, PMF.pure_bind]; erw [PMF.bind_pure_comp]
    congr 1; funext τ; obtain ⟨h1, h2⟩ := hPt τ; simp [h1, h2]
  rcases sq with ⟨i, x⟩ | ⟨⟩ | ⟨sid, subq⟩
  · refine hDet (.inl none) sim (by simp [simHandleFotSub, ProbOracleComp.runWith_pure]) fun τ => ?_
    simp [dynFotPureNet, dynPassPureNet]
  · refine hDet (.inr (.inl ())) sim
      (by simp [simHandleFotSub, ProbOracleComp.runWith_pure]) fun τ => ?_
    simp [dynFotPureNet, dynPassPureNet]
  · set st := (sim.simFOT dir sid).getD {}
    rcases subq with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · by_cases hid : i = dir
        · subst hid
          cases x with
          | send msgs =>
            have hRN : ∀ τ,
                (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot i sid).getD
                  {}).senderMsgs.isNone = st.senderMsgs.isNone := fun τ => by
              have hSM := (realFotEntry_getD_meta (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
                (sim := sim) (ideal := ideal) (track := track) (τ := τ) i sid).1
              change ((realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ i sid).getD
                {}).senderMsgs.isNone = st.senderMsgs.isNone
              cases h1 : ((realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ i sid).getD
                {}).senderMsgs <;>
                cases h2 : st.senderMsgs <;> simp [st, h1, h2] at hSM ⊢
            cases hn : st.senderMsgs.isNone with
            | true =>
              have hNone : st.senderMsgs = none := Option.isNone_iff_eq_none.mp hn
              refine hDet (.inr (.inr (.inl none)))
                (sim.setFOT i sid { st with senderMsgs := some msgs })
                (by simp [simHandleFotSub, hi, dirFotStepInput, st, hn,
                  ProbOracleComp.runWith_pure])
                fun τ => ?_
              have hEq := realOf_setFOT_corruptSend_eq hInv hi sid msgs hNone τ
              exact ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, dirFotStepInput,
                hRN τ, hn],
                by simpa [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, dirFotStepInput,
                  hRN τ, hn] using hEq.symm⟩
            | false =>
              refine hDet (.inr (.inr (.inl none))) (sim.setFOT i sid st)
                (by simp [simHandleFotSub, hi, dirFotStepInput, st, hn,
                  ProbOracleComp.runWith_pure])
                fun τ => ?_
              have hKeep := realOf_setFOT_keep_eq hInv i sid τ
              exact ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, dirFotStepInput,
                hRN τ, hn],
                by simpa [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, dirFotStepInput,
                  hRN τ, hn] using hKeep.symm⟩
          | choose _ | query =>
            refine hDet (.inr (.inr (.inl none))) (sim.setFOT i sid st)
              (by simp [simHandleFotSub, hi, dirFotStepInput, st, ProbOracleComp.runWith_pure])
              fun τ => ?_
            have hKeep := realOf_setFOT_keep_eq hInv i sid τ
            refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, dirFotStepInput],
              ?_⟩
            simpa [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, dirFotStepInput] using
              hKeep.symm
        · have hiEq : i = 1 - dir := by fin_cases i <;> fin_cases dir <;> simp_all
          have hCorR : (1 - dir) ∈ C := hiEq ▸ hi
          cases x with
          | choose b =>
            let st' := if st.receiverChoice.isNone then { st with receiverChoice := some b } else st
            refine hDet (.inr (.inr (.inl none))) (sim.setFOT dir sid st')
              (by simp [simHandleFotSub, hi, hid, dirFotStepInput, st, st',
                ProbOracleComp.runWith_pure]
                  split_ifs <;> rfl)
              fun τ => ?_
            have hRC := (realFotEntry_getD_meta (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
              (sim := sim) (ideal := ideal) (track := track) (τ := τ) dir sid).2.1
            have hRN : (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
                {}).receiverChoice.isNone =
                st.receiverChoice.isNone := by
              change ((realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir sid).getD
                {}).receiverChoice.isNone = _
              cases h1 : ((realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir sid).getD
                {}).receiverChoice <;>
                cases h2 : st.receiverChoice <;> simp [st, h1, h2] at hRC ⊢
            by_cases hrn : st.receiverChoice.isNone = true
            · have hst' : st' = { st with receiverChoice := some b } := by simp [st', hrn]
              have hMeta := realOf_setFOT_meta_eq hInv dir sid st'
                (fun _ => by rw [hst']) (fun _ => by rw [hst']) (fun hNC => absurd hCorR hNC) τ
              have hM := realFotEntry_getD_meta (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
                (sim := sim) (ideal := ideal) (track := track) (τ := τ) dir sid
              have hD : (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
                  {}).delivered =
                  st.delivered := hM.2.2.1
              have hA : (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
                  {}).aborted =
                  st.aborted := hM.2.2.2.1
              refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid,
                dirFotStepInput]; split_ifs <;> rfl, ?_⟩
              simpa [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid, dirFotStepInput,
                hRN, hrn, hst', hCorR, hD, hA] using hMeta.symm
            · have hrnF : st.receiverChoice.isNone = false := Bool.eq_false_iff.mpr hrn
              have hst' : st' = st := by simp [st', hrnF]
              have hKeep := realOf_setFOT_keep_eq hInv dir sid τ
              refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid,
                dirFotStepInput]; split_ifs <;> rfl, ?_⟩
              simpa [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid, dirFotStepInput,
                hRN, hrnF, hst'] using hKeep.symm
          | query =>
            refine hDet (.inr (.inr (.inl st.receiverOutput))) (sim.setFOT dir sid st)
              (by simp [simHandleFotSub, hi, hid, dirFotStepInput, st, ProbOracleComp.runWith_pure])
              fun τ => ?_
            have hOut : (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
                {}).receiverOutput =
                st.receiverOutput := midKernel_step_sub_fot_corruptQuery hInv dir hCorR sid τ
            have hKeep := realOf_setFOT_keep_eq hInv dir sid τ
            refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid,
              dirFotStepInput, hOut], ?_⟩
            simpa [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid, dirFotStepInput] using
              hKeep.symm
          | send _ =>
            refine hDet (.inr (.inr (.inl none))) (sim.setFOT dir sid st)
              (by simp [simHandleFotSub, hi, hid, dirFotStepInput, st, ProbOracleComp.runWith_pure])
              fun τ => ?_
            have hKeep := realOf_setFOT_keep_eq hInv dir sid τ
            refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid,
              dirFotStepInput], ?_⟩
            simpa [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid, dirFotStepInput] using
              hKeep.symm
      · refine hDet (.inr (.inr (.inl none))) (sim.setFOT dir sid st)
          (by simp [simHandleFotSub, hi, st, ProbOracleComp.runWith_pure]) fun τ => ?_
        have hKeep := realOf_setFOT_keep_eq hInv dir sid τ
        refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi], ?_⟩
        simpa [dynFotPureNet, dynPassPureNet, routedPure_inl, hi] using hKeep.symm
    · cases bq with
      | query =>
        refine hDet (.inr (.inr (.inr (.status st.status)))) (sim.setFOT dir sid st)
          (by simp [simHandleFotSub, fotStepBackdoor, st, ProbOracleComp.runWith_pure]) fun τ => ?_
        have hSt : (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD {}).status =
            st.status := (realFotEntry_getD_meta (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
          (sim := sim) (ideal := ideal) (track := track) (τ := τ) dir sid).2.2.2.2
        have hKeep := realOf_setFOT_keep_eq hInv dir sid τ
        refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor, hSt], ?_⟩
        simpa [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor] using hKeep.symm
      | abort =>
        let st' := if !st.delivered then { st with aborted := true } else st
        refine hDet (.inr (.inr (.inr .ack))) (sim.setFOT dir sid st')
          (by simp [simHandleFotSub, fotStepBackdoor, st, st', ProbOracleComp.runWith_pure]
              split_ifs <;> rfl) fun τ => ?_
        have hM := realFotEntry_getD_meta (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
          (sim := sim) (ideal := ideal) (track := track) (τ := τ) dir sid
        have hDelR : (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
            {}).delivered =
            st.delivered := hM.2.2.1
        by_cases hDel : st.delivered = true
        · have hst' : st' = st := by simp [st', hDel]
          have hKeep := realOf_setFOT_keep_eq hInv dir sid τ
          refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor]
                     split_ifs <;> rfl, ?_⟩
          simpa [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor,
            hDelR, hDel, hst'] using hKeep.symm
        · have hDelF : st.delivered = false := Bool.eq_false_iff.mpr hDel
          have hst' : st' = { st with aborted := true } := by simp [st', hDelF]
          have hMeta := realOf_setFOT_meta_eq hInv dir sid st'
            (fun _ => by rw [hst']) (fun _ => by rw [hst']) (fun _ => by rw [hst']) τ
          have hRC : (if (1 - dir) ∈ C then st.receiverChoice else
              (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
                {}).receiverChoice) =
              (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
                {}).receiverChoice := by
            dsimp only [realOf]
            cases hOld : sim.simFOT dir sid with
            | none =>
              simp only [st, hOld, realFotEntry, Option.map_none, Option.getD_none]
              split_ifs <;> rfl
            | some old =>
              simp only [st, hOld, realFotEntry, Option.map_some, Option.getD_some]
              by_cases hR : (1 - dir) ∈ C
              · simp [hR]; split_ifs <;> rfl
              · simp [hR]
          refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor]
                     split_ifs <;> rfl, ?_⟩
          simpa [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor,
            hDelR, hDelF, hst', hRC] using hMeta.symm
      | deliver =>
        by_cases hReady : (st.senderMsgs.isSome && st.receiverChoice.isSome && !st.aborted) = true
        · by_cases hLazy : (!st.delivered && decide (dir ∉ C) && decide ((1 - dir) ∈ C) &&
              decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
              decide (sid.idx < privRep κ)) = true
          · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hReady hLazy
            obtain ⟨⟨hSMs, hRCs⟩, hAbF⟩ := hReady
            obtain ⟨⟨⟨⟨⟨hDelF, hdir⟩, hCorR⟩, hot⟩, hj⟩, hk⟩ := hLazy
            obtain ⟨msgs, hMsgs⟩ := Option.isSome_iff_exists.mp hSMs
            obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hRCs
            let rIdx := rotIdx κ sid.block sid.idx sid.side
            have hrIdx : rIdx < numRots κ := rotIdx_lt hj hk sid.side
            cases hAB : sim.simABits dir sid.otId rIdx β with
            | some v =>
              let st' := { st with senderMsgs := some (msgs.setBranch β v), delivered := true }
              refine hDet (.inr (.inr (.inr .ack))) (sim.setFOT dir sid st') (by
                simp [simHandleFotSub, st, hMsgs, hβ, hAbF, hDelF, hdir, hCorR, hot, hj, hk,
                  ensureABit, rIdx, hAB, st', ProbOracleComp.runWith_pure]) fun τ => ?_
              have hM := realFotEntry_getD_meta (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
                (sim := sim) (ideal := ideal) (track := track) (τ := τ) dir sid
              have hMeta := realOf_setFOT_meta_eq hInv dir sid st'
                (fun hC => absurd hC hdir) (fun _ => by simp [st',
                  ← show st = (sim.simFOT dir sid).getD {} from rfl, hMsgs])
                (fun hNC => absurd hCorR hNC) τ
              have hRC : st.receiverChoice =
                  (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
                    {}).receiverChoice := by
                change st.receiverChoice =
                  ((realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir sid).getD
                    {}).receiverChoice
                cases hOld : sim.simFOT dir sid with
                | none => simp [st, hOld] at hMsgs
                | some old =>
                  simp only [st, hOld, Option.getD_some, realFotEntry, Option.map_some, hCorR,
                    hot, hj, hk, decide_true, Bool.and_self, ↓reduceIte]
              have hRC2 : (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
                  {}).receiverChoice =
                  some β := hRC.symm.trans hβ
              have hFot : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid =
                  realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir sid := rfl
              refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor]
                         split_ifs <;> rfl, ?_⟩
              dsimp only [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor]
              rw [hFot, hM.1, hM.2.1, hM.2.2.2.1]
              simpa [st, hMsgs, hβ, hAbF, st', hCorR, hRC2, ← hFot] using hMeta.symm
            | none =>
              have hRun : ProbOracleComp.runWith (idealPureOracle C)
                  (simHandleFotSub C (otCap κ) κ dir (.inr (.sub sid (.inr .deliver))) sim) ideal =
                  unifBool.eval.map fun v =>
                    let s1 := sim.setABit dir sid.otId rIdx β v
                    let st' : OTState Bool :=
                      { st with senderMsgs := some (msgs.setBranch β v), delivered := true }
                    ((.inr (.inr (.inr .ack)), s1.setFOT dir sid st'), ideal) := by
                have hhd : decide (dir ∉ C) = true := decide_eq_true hdir
                simp only [simHandleFotSub, st, hMsgs, Option.isSome_some, hβ, hAbF, Bool.not_false,
                  Bool.and_self, ↓reduceIte, hDelF, hhd, hCorR, hot, hj, hk, decide_true,
                  ensureABit, rIdx, hAB]
                rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample_bind]
                simp only [ProbOracleComp.runWith_pure]
                erw [PMF.bind_pure_comp, PMF.map_comp]; rfl
              rw [hRun, PMF.bind_map]
              simp only [Function.comp_def]
              let L := lensA (oc := otCap κ) (κ := κ) dir ⟨sid.otId, hot⟩ ⟨rIdx, hrIdx⟩ β
              have hPt : ∀ v (τ : FullTape (otCap κ) κ),
                  let s1 := sim.setABit dir sid.otId rIdx β v
                  let st' := { st with senderMsgs := some (msgs.setBranch β v), delivered := true }
                  let realL := realOf C (cap κ) (otCap κ) κ sim ideal track (L.set τ v)
                  let rstL := (realL.fot dir sid).getD {}
                  realOf C (cap κ) (otCap κ) κ (s1.setFOT dir sid st') ideal track τ =
                    { realL with
                      fot := Function.update realL.fot dir
                        (Function.update (realL.fot dir) sid
                          (some { rstL with delivered := true })) } := by
                intro v τ s1 st' realL rstL
                have hInv1 := goodInv_fotSub_setABit hInv hdir hCorR hot hj hk hSMs hβ hAB v
                have hMeta := realOf_setFOT_meta_eq hInv1 dir sid st'
                  (fun hC => absurd hC hdir)
                  (fun _ => by
                    simp only [st', ComOTSimState.setABit, Option.isSome_some]
                    exact hSMs.symm)
                  (fun hNC => absurd hCorR hNC) τ
                have hSetAB := realOf_setABit_eq (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
                  (ideal := ideal) (track := track) (τ := τ) (v := v) hot hrIdx hAB
                have hM1 := realFotEntry_getD_meta (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
                  (sim := s1) (ideal := ideal) (track := track) (τ := τ) dir sid
                have hRC1 : st.receiverChoice =
                    ((realFotEntry C (cap κ) (otCap κ) κ s1 ideal track τ dir sid).getD
                      {}).receiverChoice := by
                  cases hOld : sim.simFOT dir sid with
                  | none => simp [st, hOld] at hMsgs
                  | some old =>
                    simp only [st, s1, ComOTSimState.setABit, hOld, Option.getD_some, realFotEntry,
                      Option.map_some, hCorR, hot, hj, hk, decide_true, Bool.and_self, ↓reduceIte]
                have hAb1 : st.aborted = rstL.aborted := by
                  have hFotAB := congrFun (congrFun (congrArg RealFlatState.fot hSetAB) dir) sid
                  dsimp only [rstL]; rw [← hFotAB]; exact hM1.2.2.2.1.symm
                have hRC2 : st.receiverChoice = rstL.receiverChoice := by
                  have hFotAB := congrFun (congrFun (congrArg RealFlatState.fot hSetAB) dir) sid
                  dsimp only [rstL]; rw [← hFotAB]; exact hRC1
                dsimp only [realL, rstL] at hMeta hSetAB hAb1 hRC2 ⊢
                rw [hSetAB] at hMeta
                simpa [st', hCorR, hRC2, hAb1] using hMeta
              have hRhs : (unifBool.eval.bind fun v =>
                  (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
                    ((.inr (.inr (.inr .ack)) : RoutedNetR (OTOutput Bool)
                        (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)),
                      packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ
                        ((sim.setABit dir sid.otId rIdx β v).setFOT dir sid
                          { st with senderMsgs := some (msgs.setBranch β v), delivered := true })
                        ideal track τ))) =
                  (unifBool.eval.bind fun v =>
                    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
                      let realL := realOf C (cap κ) (otCap κ) κ sim ideal track (L.set τ v)
                      let rstL := (realL.fot dir sid).getD {}
                      ((.inr (.inr (.inr .ack)) : RoutedNetR (OTOutput Bool)
                          (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)),
                        packReal cap otCap κ C
                          { realL with
                            fot := Function.update realL.fot dir
                              (Function.update (realL.fot dir) sid
                                (some { rstL with delivered := true })) })) := by
                congr 1; funext v; congr 1; funext τ; rw [hPt v τ]
              rw [hRhs]
              let F : FullTape (otCap κ) κ → _ := fun τ =>
                let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
                let rst := (real.fot dir sid).getD {}
                ((.inr (.inr (.inr .ack)) : RoutedNetR (OTOutput Bool)
                    (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)),
                  packReal cap otCap κ C
                    { real with
                      fot := Function.update real.fot dir
                        (Function.update (real.fot dir) sid
                          (some { rst with delivered := true })) })
              have hLHS : (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
                  let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
                  let res := dynFotPureNet C dir (.inr (.sub sid (.inr .deliver))) (real.fot dir)
                  PMF.pure (res.1, packReal cap otCap κ C
                    { real with fot := Function.update real.fot dir res.2 })) =
                  (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map F := by
                rw [← PMF.bind_pure_comp]; congr 1; funext τ
                have hM := realFotEntry_getD_meta (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
                  (sim := sim) (ideal := ideal) (track := track) (τ := τ) dir sid
                have hFot : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid =
                    realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir sid := rfl
                dsimp only [Function.comp_apply, F, dynFotPureNet, dynPassPureNet, routedPure_inr,
                  fotStepBackdoor]
                rw [hFot, hM.1, hM.2.1, hM.2.2.2.1]
                simp [st, hMsgs, hβ, hAbF, ← hFot]
              rw [hLHS, ← L.uniform_bind_eager F]
              pmf_swap
          · have hLazyF : (!st.delivered && decide (dir ∉ C) && decide ((1 - dir) ∈ C) &&
                decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
                decide (sid.idx < privRep κ)) = false := Bool.eq_false_iff.mpr hLazy
            let st' := { st with delivered := true }
            refine hDet (.inr (.inr (.inr .ack))) (sim.setFOT dir sid st')
              (by simp only [simHandleFotSub, st, hReady, ↓reduceIte, hLazyF, Bool.false_eq_true,
                    st', ProbOracleComp.runWith_pure])
              fun τ => ?_
            have hM := realFotEntry_getD_meta (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
              (sim := sim) (ideal := ideal) (track := track) (τ := τ) dir sid
            have hMeta := realOf_setFOT_meta_eq hInv dir sid st'
              (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) τ
            have hRC : (if (1 - dir) ∈ C then st.receiverChoice else
                (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
                  {}).receiverChoice) =
                (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
                  {}).receiverChoice := by
              dsimp only [realOf]
              cases hOld : sim.simFOT dir sid with
              | none =>
                simp only [st, hOld, realFotEntry, Option.map_none, Option.getD_none]
                split_ifs <;> rfl
              | some old =>
                simp only [st, hOld, realFotEntry, Option.map_some, Option.getD_some]
                by_cases hR : (1 - dir) ∈ C
                · simp [hR]; split_ifs <;> rfl
                · simp [hR]
            have hFot : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid =
                realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir sid := rfl
            refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor]
                       split_ifs <;> rfl, ?_⟩
            dsimp only [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor]
            rw [hFot, hM.1, hM.2.1, hM.2.2.2.1, hReady]
            simpa [st', hRC, ← hFot] using hMeta.symm
        · have hReadyF : (st.senderMsgs.isSome && st.receiverChoice.isSome && !st.aborted) =
            false :=
            Bool.eq_false_iff.mpr hReady
          refine hDet (.inr (.inr (.inr .ack))) (sim.setFOT dir sid st)
            (by simp [simHandleFotSub, st, hReadyF, ProbOracleComp.runWith_pure]) fun τ => ?_
          have hM := realFotEntry_getD_meta (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
            (sim := sim) (ideal := ideal) (track := track) (τ := τ) dir sid
          have hFot : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid =
              realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir sid := rfl
          have hKeep := realOf_setFOT_keep_eq hInv dir sid τ
          refine ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor]
                     split_ifs <;> rfl, ?_⟩
          dsimp only [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor]
          rw [hFot, hM.1, hM.2.1, hM.2.2.2.1, hReadyF]
          simpa [← hFot] using hKeep.symm

private theorem midKernel_step_sub_fot_slot (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin 3) (dir : Fin 2)
    (sq : RoutedNetQ 2 (comOTSubIn j) (comOTSubNetQ j))
    (sim : ComOTSimState) (ideal : ComOTState) (track : MidTrack)
    (hInv : GoodInv C cap otCap κ sim ideal track)
    (sq' : RoutedNetQ 2 (SubSessionInput ComOTSid (OTInput Bool))
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
    (wrapR : RoutedNetR (OTOutput Bool) (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) →
      RoutedNetR ComOTOutput ComOTFullNetR)
    (hLhs : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let res := dynFotPureNet C dir sq' (real.fot dir)
      Machine.closeEval (((corruptRouter C (comOTProtocol cap otCap κ C)).handle
        (.inr (.inr (.sub j sq)))).run (packReal cap otCap κ C real)) =
      PMF.pure (wrapR res.1,
        packReal cap otCap κ C { real with fot := Function.update real.fot dir res.2 }))
    (hm : (((comOTSim cap otCap κ C).handle (.inr (.sub j sq))).run sim) =
      (fun p => (wrapR p.1, p.2)) <$> simHandleFotSub C (otCap κ) κ dir sq' sim) :
    (midKernel cap otCap κ C (.good sim ideal track)).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle (.inr (.inr (.sub j sq)))).run s₁)) =
      (Machine.closeEval (((midMachine cap otCap κ C).handle (.inr (.inr (.sub j sq)))).run
          (.good sim ideal track))).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  rw [midKernel_bind_midHandle_inr]
  dsimp only [midKernel, updateTrack]
  rw [PMF.bind_map]
  erw [hm, ProbOracleComp.runWith_map, PMF.bind_map]
  have hD := congrArg (PMF.map fun (p : _ × _) => (wrapR p.1, p.2))
    (midKernel_step_sub_fot_dir cap otCap κ C dir sq' sim ideal track hInv)
  have hLhsEq : (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      Machine.closeEval (((corruptRouter C (comOTProtocol cap otCap κ C)).handle
        (.inr (.inr (.sub j sq)))).run (packReal cap otCap κ C
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ)))) =
      PMF.map (fun (p : _ × _) => (wrapR p.1, p.2))
        ((PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind fun τ =>
          let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
          let res := dynFotPureNet C dir sq' (real.fot dir)
          PMF.pure (res.1, packReal cap otCap κ C
            { real with fot := Function.update real.fot dir res.2 })) := by
    rw [PMF.map_bind]; congr 1; funext τ; rw [hLhs τ, PMF.pure_map]
  erw [hLhsEq, hD]
  simp only [PMF.map_bind, PMF.map_comp]; rfl

private theorem midKernel_step_sub_fot (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin 3) (hj : j ≠ 0)
    (sq : RoutedNetQ 2 (comOTSubIn j) (comOTSubNetQ j))
    (sim : ComOTSimState) (ideal : ComOTState) (track : MidTrack)
    (hInv : GoodInv C cap otCap κ sim ideal track) :
    (midKernel cap otCap κ C (.good sim ideal track)).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle (.inr (.inr (.sub j sq)))).run s₁)) =
      (Machine.closeEval (((midMachine cap otCap κ C).handle (.inr (.inr (.sub j sq)))).run
          (.good sim ideal track))).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  fin_cases j
  · exact (hj rfl).elim
  · exact midKernel_step_sub_fot_slot cap otCap κ C 1 0 sq
      sim ideal track hInv sq (fun r => .inr (.inr ⟨1, r⟩))
      (fun τ => closeEval_real_sub_fotFwd cap otCap κ C sq _) rfl
  · exact midKernel_step_sub_fot_slot cap otCap κ C 2 1 sq
      sim ideal track hInv sq (fun r => .inr (.inr ⟨2, r⟩))
      (fun τ => closeEval_real_sub_fotRev cap otCap κ C sq _) rfl

/-- Exact `0`-error single-step `midKernel` intertwining on all non-outer queries (honest party
inputs, corrupt party-port queries, slot-`0` `fHComAnd` subroutine queries, and slot-`1`/`2`
dynamic `fot Bool` subroutine queries). -/
theorem midKernel_step_nonOuter (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × ComOTInput) ⊕ RoutedNetQ 2 ComOTInput ComOTFullNetQ)
    (hq : ∀ nq, q ≠ .inr (.inr (.outer nq)))
    (s : (midMachine cap otCap κ C).State) (hs : midInv cap otCap κ C s) :
    (midKernel cap otCap κ C s).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle q).run s₁)) =
      (Machine.closeEval (((midMachine cap otCap κ C).handle q).run s)).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  cases s with
  | escaped real => exact midKernel_bind_midHandle_escaped cap otCap κ C q real
  | good sim ideal track =>
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | ⟨j, sq⟩
    · exact midKernel_step_inl cap otCap κ C i x (.good sim ideal track) hs
    · exact midKernel_step_inr_inl cap otCap κ C i x sim ideal track
    · exact (hq nq rfl).elim
    · by_cases hj : j = 0
      · subst hj; exact midKernel_step_sub_hcom cap otCap κ C sq (.good sim ideal track) hs
      · exact midKernel_step_sub_fot cap otCap κ C j hj sq sim ideal track hs

end Cslib.Crypto.Protocols.UC
