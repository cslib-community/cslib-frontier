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
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): Dynamic `fot Bool` Subroutine Intertwining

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
      (sim.setFOT dir sid st').simFOT d' sid' = sim.simFOT d' sid' := fun d' sid' hne =>
    update₂_of_ne sim.simFOT dir d' sid sid' _ hne
  have hYEq : ∀ s ot r, (1 - s) ∉ C → ot < otCap κ →
      (∀ (h1 : s = dir) (h2 : ot = sid.otId),
        ((sim.simFOT dir ⟨ot, (decodeRot κ r).block, (decodeRot κ r).idx,
          (decodeRot κ r).side⟩).getD {}).senderMsgs.isSome = true) →
      effY C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot) (getSlotTape τ s ot) r =
        effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r := by
    intro s ot r _ _ hSome
    unfold effY
    dsimp only
    split_ifs with hsC
    · by_cases hEq : s = dir ∧
          (⟨ot, (decodeRot κ r).block, (decodeRot κ r).idx, (decodeRot κ r).side⟩ : ComOTSid) = sid
      · exfalso
        rcases hEq with ⟨rfl, hSid⟩
        have hS := hSome rfl (congrArg ComOTSid.otId hSid)
        simp [hSid, hNone] at hS
      · rw [hFOT_ne s _ (not_and_or.mp hEq)]
    · rfl
  have hZAll : ∀ s ot, (1 - s) ∉ C → ot < otCap κ →
      (∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
        ((sim.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs.isSome = true) →
      effZ C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot) (getSlotTape τ s ot) =
        effZ C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) := fun s ot hr hot hAll =>
    funext fun j => by
      unfold effZ effBlockY
      dsimp only
      by_cases hj : j < majWidth κ
      · simp only [hj, ↓reduceIte]
        congr 1
        refine xorRange_congr fun k hk => hYEq s ot _ hr hot fun h1 _ => ?_
        subst h1
        rw [decodeRot_rotIdx hk]
        exact hAll j hj k hk _
      · simp only [hj, ↓reduceIte]
  dsimp only [real, rst, realOf]
  rw [RealFlatState.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [ComOTHybridState.mk.injEq]
    refine ⟨rfl, rfl, rfl, rfl, rfl, funext fun s => funext fun ot => ?_⟩
    have hSR : (sim.setFOT dir sid st').simRecv = sim.simRecv := rfl
    unfold realRecvPhase
    simp only [hSR]
    by_cases hr : (1 - s) ∈ C
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      by_cases hot : ot < otCap κ
      · have hR := hInv.recvSlot s hr ot hot
        have hStAll : 3 ≤ (sim.simRecv s ot).stage → sim.simRecv s ot ≠ .aborted →
            (∀ r < numRots κ, effY C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot)
                (getSlotTape τ s ot) r =
              effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r) ∧
            ∀ w, effWire C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot)
                (getSlotTape τ s ot) w =
              effWire C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) w :=
          fun h3 hne => by
            have hAll : ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
                ((sim.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs.isSome = true :=
              fun j hj k hk side => by
                refine (hR.afterRotRecv j hj k hk side (Or.inl ?_)).2.2
                cases hph : sim.simRecv s ot with
                | rotRecv _ _ => simp [hph, SimRecvPhase.stage] at h3
                | _ =>
                  rw [hph] at h3 hne
                  exact ⟨h3, hne⟩
            refine ⟨fun r hrlt => hYEq s ot r hr hot fun h1 _ => ?_,
              fun w => by unfold effWire; rw [hZAll s ot hr hot hAll]⟩
            have hd := decodeRot_lt hrlt
            exact h1 ▸ hAll _ hd.1 _ hd.2 _
        have hEqD : ∀ d hu wc, 3 ≤ (sim.simRecv s ot).stage → sim.simRecv s ot ≠ .aborted →
            realRecvData C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot)
              (getSlotTape τ s ot) d (numRots κ) (numRots κ) hu wc =
            realRecvData C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot)
              d (numRots κ) (numRots κ) hu wc := fun d hu wc h3 hne => by
          obtain ⟨hYAll, hW⟩ := hStAll h3 hne
          unfold realRecvData
          congr 1
          · exact funext fun r => by split_ifs with h <;> [exact hYAll r h; rfl]
          · exact funext fun w => by split_ifs with h <;> [exact hW w; rfl]
        cases hph : sim.simRecv s ot with
        | idle => cases (ideal.otSlots s ot).recvSub <;> rfl
        | done _ _ _ | aborted | rotChoose _ _ => rfl
        | rotRecv d idx =>
          have hidx : idx < numRots κ := by simpa [hph] using hR.idxBounds
          simp only [RecvOTPhase.rotRecv.injEq, and_true]
          unfold realRecvData
          simp only [RecvOTData.mk.injEq, Nat.not_lt_zero, Bool.false_eq_true, ↓reduceIte,
            true_and, and_true]
          funext r
          split_ifs with hrlt
          · refine hYEq s ot r hr hot fun h1 _ => ?_
            have hd := decodeRot_lt (lt_trans hrlt hidx)
            have hrot := rotIdx_decodeRot κ r
            simpa [h1, hph, hrot] using
              (hR.afterRotRecv _ hd.1 _ hd.2 _ (Or.inl (by simpa [hph, hrot] using hrlt))).2.2
          · rfl
        | waitCoinS d _ | coinSend d _ | auditStep d _ | stage1Init d | stage1Delta d _
        | stage2Z d _ | stage2Circ d _ | stage6OpenD d | stage6Finish d =>
          dsimp only
          rw [hEqD d _ _ (by simp [hph, SimRecvPhase.stage]) (by simp [hph])]
      · have ho := hInv.outOfRangeIdle s ot (by omega)
        simp [ho.2.1, ho.2.2.2.2.1]
  · rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
    refine ⟨funext fun p => ?_, rfl⟩
    by_cases hpC : p ∈ C
    · simp [realBank, hpC, ComOTSimState.setFOT]
    · have hBits := realBank_bits_eq_of_scratch (sim₁ := sim) (sim₂ := sim.setFOT dir sid st') hpC
        (fun _ _ => rfl) (fun _ _ => rfl) fun id hge hs => by
          have hlt := (hInv.bankRel p).simBitsLt id hs
          have hot := slotOTId_lt_of_lt hge hlt
          have hpos : 0 < comOTStride κ := by unfold comOTStride; omega
          have hoff : slotOff (cap κ) κ id < comOTStride κ := Nat.mod_lt _ hpos
          have hidEq : id = otBase (cap κ) κ (slotOTId (cap κ) κ id) + slotOff (cap κ) κ id := by
            unfold otBase slotOTId slotOff
            have hdm := Nat.div_add_mod (id - cap κ) (comOTStride κ)
            rw [Nat.mul_comm] at hdm
            omega
          have hR := hInv.recvSlot (1 - p) (by rwa [fin2_sub_self]) (slotOTId (cap κ) κ id) hot
          have hAllOf : 9 * numPairs κ < slotOff (cap κ) κ id →
              ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
                ((sim.simFOT (1 - p) ⟨slotOTId (cap κ) κ id, j, k, side⟩).getD
                  {}).senderMsgs.isSome = true := fun hgt =>
            hR.recvScratchHasSender.2 ⟨slotOff (cap κ) κ id, by omega,
              hoff, by rwa [fin2_sub_self, ← hidEq]⟩
          unfold effScratchBit effScratchOff
          dsimp only
          split_ifs with h1 h2 h3 h4 h5 h6
          · rfl
          · rfl
          · rfl
          · refine hYEq (1 - p) (slotOTId (cap κ) κ id) _ (by rwa [fin2_sub_self]) hot fun hDir _ =>
              ?_
            have hrlt : (slotOff (cap κ) κ id - 5 * numPairs κ) / 2 < numRots κ := by
              unfold numRots
              omega
            have hdec := decodeRot_lt hrlt
            have hyEq : ySlot (cap κ) κ (slotOTId (cap κ) κ id)
                (decodeRot κ ((slotOff (cap κ) κ id - 5 * numPairs κ) / 2)).block
                (decodeRot κ ((slotOff (cap κ) κ id - 5 * numPairs κ) / 2)).idx
                (decodeRot κ ((slotOff (cap κ) κ id - 5 * numPairs κ) / 2)).side = id := by
              unfold ySlot
              rw [rotIdx_decodeRot]
              omega
            have hS := hR.recvScratchHasSender.1 _ hdec.1 _ hdec.2 _ (by rwa [fin2_sub_self, hyEq])
            rwa [hDir] at hS
          · rfl
          · exact congrFun (hZAll (1 - p) _ (by rwa [fin2_sub_self]) hot (hAllOf (by omega))) _
          · unfold effWire
            rw [hZAll (1 - p) _ (by rwa [fin2_sub_self]) hot (hAllOf (by omega))]
      unfold realBank
      simp only [hpC, ↓reduceIte, ComOTSimState.setFOT, HComState.mk.injEq, true_and, and_true]
      simpa only [realBank, hpC, ↓reduceIte, ComOTSimState.setFOT] using hBits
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
    · have hne := not_and_or.mp hEq
      have hUpd : Function.update (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ) dir
          (Function.update (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir) sid
            (some { rst with senderMsgs := some msgs }))
          d' sid' = realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ d' sid' :=
        update₂_of_ne _ dir d' sid sid' _ hne
      dsimp only [rst, real, realOf] at hUpd
      rw [hUpd]
      exact realFotEntry_congr d' sid' (hFOT_ne d' sid' hne)
        (fun _ _ => effA_congr rfl (fun _ => rfl) (fun _ _ => rfl) rfl) (fun _ _ _ => rfl)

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
      (sim.setFOT dir sid st').simFOT d' sid' = sim.simFOT d' sid' := fun d' sid' hne =>
    update₂_of_ne sim.simFOT dir d' sid sid' _ hne
  have hSM_all : ∀ d' sid', d' ∈ C →
      (((sim.setFOT dir sid st').simFOT d' sid').getD {}).senderMsgs =
        ((sim.simFOT d' sid').getD {}).senderMsgs := fun d' sid' hd' => by
    by_cases hEq : d' = dir ∧ sid' = sid
    · rcases hEq with ⟨rfl, rfl⟩
      simp only [ComOTSimState.setFOT, Function.update_self, Option.getD_some]
      exact hSM hd'
    · rw [hFOT_ne d' sid' (not_and_or.mp hEq)]
  have hYZ : ∀ s ot,
      (∀ r, effY C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot)
          (getSlotTape τ s ot) r =
        effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r) ∧
      effZ C (cap κ) κ s ot (sim.setFOT dir sid st') ideal (track s ot) (getSlotTape τ s ot) =
        effZ C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) := fun s ot =>
    effYZ_congr (fun _ _ _ => rfl) (fun hsC j k side => hSM_all s ⟨ot, j, k, side⟩ hsC)
      (fun _ => rfl) rfl
  dsimp only [real, realOf]
  rw [RealFlatState.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [ComOTHybridState.mk.injEq]
    refine ⟨rfl, rfl, rfl, rfl, rfl, funext fun s => funext fun ot => ?_⟩
    have hSR : (sim.setFOT dir sid st').simRecv = sim.simRecv := rfl
    unfold realRecvPhase realRecvData effWire
    simp only [hSR, (hYZ s ot).1, (hYZ s ot).2]
  · rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
    refine ⟨funext fun p => ?_, rfl⟩
    by_cases hpC : p ∈ C
    · simp [realBank, hpC, ComOTSimState.setFOT]
    · have hBits := realBank_bits_eq_of_scratch (c := cap κ) (oc := otCap κ) (κ := κ)
        (sim₁ := sim) (sim₂ := sim.setFOT dir sid st') (ideal₁ := ideal) (ideal₂ := ideal)
        (track := track) (τ := τ) hpC (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ _ =>
          effScratchBit_congr hpC (fun _ _ _ _ => rfl) (fun sid' hs _ => hSM_all _ sid' hs)
            (fun _ => rfl) rfl
      unfold realBank
      simp only [hpC, ↓reduceIte, ComOTSimState.setFOT, HComState.mk.injEq, true_and, and_true]
      simpa only [realBank, hpC, ↓reduceIte, ComOTSimState.setFOT] using hBits
  · funext d' sid'
    by_cases hEq : d' = dir ∧ sid' = sid
    · rcases hEq with ⟨rfl, rfl⟩
      simp
    · have hne := not_and_or.mp hEq
      have hUpd : Function.update (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ) dir
          (Function.update (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ dir) sid
            (realFotEntry C (cap κ) (otCap κ) κ (sim.setFOT dir sid st') ideal track τ dir sid))
          d' sid' = realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ d' sid' :=
        update₂_of_ne _ dir d' sid sid' _ hne
      rw [hUpd]
      exact realFotEntry_congr d' sid' (hFOT_ne d' sid' hne)
        (fun _ _ => effA_congr rfl (fun _ => rfl) (fun _ _ => rfl) rfl) (fun _ _ _ => rfl)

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
      o₁.map (fun _ => f) = o₂.map (fun _ => f) := fun o₁ o₂ _ h => by
    cases o₁ <;> cases o₂ <;> simp at h ⊢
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
          · exact absurd (hSM_h hd) (by simp [hN])
      · by_cases hr : (1 - dir) ∈ C
        · simp [hr]
        · simp only [hr, ↓reduceIte]
          cases hN : st'.receiverChoice
          · rfl
          · exact absurd (hRC_h hr) (by simp [hN])
    | some old =>
      simp only [hOld, Option.getD_some] at hSM_c hSM_h hRC_h
      simp only [rst, realFotEntry, hOld, Option.map_some, Option.getD_some, hRng, ↓reduceIte,
        OTState.mk.injEq, and_true]
      refine ⟨?_, ?_⟩
      · by_cases hd : dir ∈ C
        · simp [hd, hSM_c hd]
        · simp only [hd, ↓reduceIte]
          exact hMapEq _ _ _ (hSM_h hd)
      · by_cases hr : (1 - dir) ∈ C
        · simp [hr]
        · simp only [hr, ↓reduceIte]
          exact hMapEq _ _ _ (hRC_h hr)
  · have hRngF := Bool.eq_false_iff.mpr hRng
    have hOut : ¬(sid.otId < otCap κ ∧ sid.block < majWidth κ ∧ sid.idx < privRep κ) :=
      fun ⟨h1, h2, h3⟩ => hRng (by simp [h1, h2, h3])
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
            · exact absurd (hSM_h hd) (by simp [hN])
        · by_cases hr : (1 - dir) ∈ C
          · simp [hr]
          · simp only [hr, ↓reduceIte]
            cases hN : rc
            · rfl
            · exact absurd (hRC_h hr) (by simp [hN])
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

private theorem isNone_eq_of_isSome_eq {α : Type} {o₁ o₂ : Option α}
    (h : o₁.isSome = o₂.isSome) : o₁.isNone = o₂.isNone := by
  cases o₁ <;> cases o₂ <;> simp_all

private theorem realOf_fot_if_corrupt_rc {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack} {τ : FullTape oc κ}
    (dir : Fin 2) (sid : ComOTSid) :
    let st := (sim.simFOT dir sid).getD {}
    let rst := ((realOf C c oc κ sim ideal track τ).fot dir sid).getD {}
    (if (1 - dir) ∈ C then st.receiverChoice else rst.receiverChoice) = rst.receiverChoice := by
  dsimp only [realOf]
  cases hOld : sim.simFOT dir sid with
  | none =>
    simp only [hOld, realFotEntry, Option.map_none, Option.getD_none]
    split_ifs <;> rfl
  | some old =>
    simp only [hOld, realFotEntry, Option.map_some, Option.getD_some]
    by_cases hR : (1 - dir) ∈ C
    · simp only [hR, ↓reduceIte]
      split_ifs <;> rfl
    · simp [hR]

private theorem realOf_setFOT_flags_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (dir : Fin 2) (sid : ComOTSid)
    (st' : OTState Bool)
    (hSM_c : dir ∈ C → st'.senderMsgs = ((sim.simFOT dir sid).getD {}).senderMsgs)
    (hSM_h : dir ∉ C → st'.senderMsgs.isSome = ((sim.simFOT dir sid).getD {}).senderMsgs.isSome)
    (hRC : st'.receiverChoice = ((sim.simFOT dir sid).getD {}).receiverChoice)
    (τ : FullTape (otCap κ) κ) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let rst := (real.fot dir sid).getD {}
    realOf C (cap κ) (otCap κ) κ (sim.setFOT dir sid st') ideal track τ =
      { real with
        fot := Function.update real.fot dir
          (Function.update (real.fot dir) sid
            (some { rst with delivered := st'.delivered, aborted := st'.aborted })) } := by
  have hMeta := realOf_setFOT_meta_eq hInv dir sid st' hSM_c hSM_h (fun _ => congrArg _ hRC) τ
  have hRC_eq := realOf_fot_if_corrupt_rc (C := C) (c := cap κ) (oc := otCap κ) (κ := κ)
    (sim := sim) (ideal := ideal) (track := track) (τ := τ) dir sid
  simpa only [hRC, hRC_eq] using hMeta

/-- Deterministic-step wrapper for `midKernel_step_sub_fot_dir` (reused across all non-lazy
dynamic `fot` cases). -/
private theorem midKernel_fot_det {cap otCap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {dir : Fin 2}
    {sq : RoutedNetQ 2 (SubSessionInput ComOTSid (OTInput Bool))
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor))}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (r : RoutedNetR (OTOutput Bool) (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply))
    (sim' : ComOTSimState)
    (hRun : ProbOracleComp.runWith (idealPureOracle C)
        (simHandleFotSub C (otCap κ) κ dir sq sim) ideal = PMF.pure ((r, sim'), ideal))
    (hPt : ∀ τ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let res := dynFotPureNet C dir sq (real.fot dir)
      res.1 = r ∧ { real with fot := Function.update real.fot dir res.2 } =
        realOf C (cap κ) (otCap κ) κ sim' ideal track τ) :
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let res := dynFotPureNet C dir sq (real.fot dir)
      PMF.pure (res.1, packReal cap otCap κ C
        { real with fot := Function.update real.fot dir res.2 })) =
    (ProbOracleComp.runWith (idealPureOracle C)
        (simHandleFotSub C (otCap κ) κ dir sq sim) ideal).bind fun ((r, sim'), ideal') =>
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        (r, packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track τ)) := by
  rw [hRun, PMF.pure_bind]
  erw [PMF.bind_pure_comp]
  congr 1
  funext τ
  obtain ⟨h1, h2⟩ := hPt τ
  simp [h1, h2]

/-- No-op `setFOT` wrapper for `midKernel_step_sub_fot_dir` (reused across all 9 keep branches). -/
private theorem midKernel_fot_keep {cap otCap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {dir : Fin 2}
    {sq : RoutedNetQ 2 (SubSessionInput ComOTSid (OTInput Bool))
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor))}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (sid : ComOTSid)
    (r : RoutedNetR (OTOutput Bool) (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply))
    (hRun : ProbOracleComp.runWith (idealPureOracle C)
        (simHandleFotSub C (otCap κ) κ dir sq sim) ideal =
      PMF.pure ((r, sim.setFOT dir sid ((sim.simFOT dir sid).getD {})), ideal))
    (hPt : ∀ τ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      dynFotPureNet C dir sq (real.fot dir) =
        (r, Function.update (real.fot dir) sid (some ((real.fot dir sid).getD {})))) :
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let res := dynFotPureNet C dir sq (real.fot dir)
      PMF.pure (res.1, packReal cap otCap κ C
        { real with fot := Function.update real.fot dir res.2 })) =
    (ProbOracleComp.runWith (idealPureOracle C)
        (simHandleFotSub C (otCap κ) κ dir sq sim) ideal).bind fun ((r, sim'), ideal') =>
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        (r, packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track τ)) :=
  midKernel_fot_det r _ hRun fun τ => by
    dsimp only
    rw [hPt τ]
    exact ⟨rfl, (realOf_setFOT_keep_eq hInv dir sid τ).symm⟩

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
  rcases sq with ⟨i, x⟩ | ⟨⟩ | ⟨sid, subq⟩
  · exact midKernel_fot_det (.inl none) sim
      (by simp [simHandleFotSub, ProbOracleComp.runWith_pure]) fun _ => by
        simp [dynFotPureNet, dynPassPureNet]
  · exact midKernel_fot_det (.inr (.inl ())) sim
      (by simp [simHandleFotSub, ProbOracleComp.runWith_pure]) fun _ => by
        simp [dynFotPureNet, dynPassPureNet]
  · set st := (sim.simFOT dir sid).getD {}
    have hM : ∀ τ,
        let rst := ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD {}
        rst.senderMsgs.isSome = st.senderMsgs.isSome ∧
        rst.receiverChoice.isSome = st.receiverChoice.isSome ∧
        rst.delivered = st.delivered ∧ rst.aborted = st.aborted ∧ rst.status = st.status :=
      fun τ => realFotEntry_getD_meta dir sid
    rcases subq with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · by_cases hid : i = dir
        · subst hid
          cases x with
          | send msgs =>
            have hRN := fun τ => isNone_eq_of_isSome_eq (hM τ).1
            cases hn : st.senderMsgs.isNone with
            | true =>
              refine midKernel_fot_det (.inr (.inr (.inl none)))
                (sim.setFOT i sid { st with senderMsgs := some msgs })
                (by simp [simHandleFotSub, hi, dirFotStepInput, st, hn,
                  ProbOracleComp.runWith_pure]) fun τ =>
                ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, dirFotStepInput,
                  hRN τ, hn],
                 by simpa [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, dirFotStepInput,
                   hRN τ, hn] using (realOf_setFOT_corruptSend_eq hInv hi sid msgs
                     (Option.isNone_iff_eq_none.mp hn) τ).symm⟩
            | false =>
              exact midKernel_fot_keep hInv sid (.inr (.inr (.inl none)))
                (by simp [simHandleFotSub, hi, dirFotStepInput, st, hn,
                  ProbOracleComp.runWith_pure]) fun τ => by
                    simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, dirFotStepInput,
                      hRN τ, hn]
          | choose _ | query =>
            exact midKernel_fot_keep hInv sid (.inr (.inr (.inl none)))
              (by simp [simHandleFotSub, hi, dirFotStepInput, ProbOracleComp.runWith_pure])
              fun _ => by simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, dirFotStepInput]
        · have hCorR : (1 - dir) ∈ C :=
            (show i = 1 - dir by fin_cases i <;> fin_cases dir <;> simp_all) ▸ hi
          cases x with
          | choose b =>
            have hRN := fun τ => isNone_eq_of_isSome_eq (hM τ).2.1
            by_cases hrn : st.receiverChoice.isNone = true
            · refine midKernel_fot_det (.inr (.inr (.inl none)))
                (sim.setFOT dir sid { st with receiverChoice := some b })
                (by simp [simHandleFotSub, hi, hid, dirFotStepInput, st, hrn,
                  ProbOracleComp.runWith_pure]) fun τ => ?_
              have hMeta := realOf_setFOT_meta_eq hInv dir sid { st with receiverChoice := some b }
                (fun _ => rfl) (fun _ => rfl) (fun hNC => absurd hCorR hNC) τ
              exact ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid,
                dirFotStepInput, hRN τ, hrn],
                by simpa [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid, dirFotStepInput,
                  hRN τ, hrn, hCorR, (hM τ).2.2.1, (hM τ).2.2.2.1] using hMeta.symm⟩
            · have hrnF := Bool.eq_false_iff.mpr hrn
              exact midKernel_fot_keep hInv sid (.inr (.inr (.inl none)))
                (by simp [simHandleFotSub, hi, hid, dirFotStepInput, st, hrnF,
                  ProbOracleComp.runWith_pure]) fun τ => by
                    simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid, dirFotStepInput,
                      hRN τ, hrnF]
          | query =>
            exact midKernel_fot_keep hInv sid (.inr (.inr (.inl st.receiverOutput)))
              (by simp [simHandleFotSub, hi, hid, dirFotStepInput, st, ProbOracleComp.runWith_pure])
              fun τ => by
                have hQ : (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot dir sid).getD
                    {}).receiverOutput = st.receiverOutput :=
                  midKernel_step_sub_fot_corruptQuery hInv dir hCorR sid τ
                simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid, dirFotStepInput, hQ]
          | send _ =>
            exact midKernel_fot_keep hInv sid (.inr (.inr (.inl none)))
              (by simp [simHandleFotSub, hi, hid, dirFotStepInput, ProbOracleComp.runWith_pure])
              fun _ => by
                simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi, hid, dirFotStepInput]
      · exact midKernel_fot_keep hInv sid (.inr (.inr (.inl none)))
          (by simp [simHandleFotSub, hi, ProbOracleComp.runWith_pure]) fun _ => by
            simp [dynFotPureNet, dynPassPureNet, routedPure_inl, hi]
    · cases bq with
      | query =>
        exact midKernel_fot_keep hInv sid (.inr (.inr (.inr (.status st.status))))
          (by simp [simHandleFotSub, fotStepBackdoor, st, ProbOracleComp.runWith_pure]) fun τ => by
            simp [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor, (hM τ).2.2.2.2]
      | abort =>
        by_cases hDel : st.delivered = true
        · exact midKernel_fot_keep hInv sid (.inr (.inr (.inr .ack)))
            (by simp [simHandleFotSub, fotStepBackdoor, st, hDel, ProbOracleComp.runWith_pure])
            fun τ => by
              simp [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor,
                (hM τ).2.2.1, hDel]
        · have hDelF := Bool.eq_false_iff.mpr hDel
          refine midKernel_fot_det (.inr (.inr (.inr .ack)))
            (sim.setFOT dir sid { st with aborted := true })
            (by simp [simHandleFotSub, fotStepBackdoor, st, hDelF, ProbOracleComp.runWith_pure])
            fun τ =>
              ⟨by simp [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor,
                (hM τ).2.2.1, hDelF],
               by simpa [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor,
                 (hM τ).2.2.1, hDelF] using (realOf_setFOT_flags_eq hInv dir sid
                   { st with aborted := true } (fun _ => rfl) (fun _ => rfl) rfl τ).symm⟩
      | deliver =>
        have hDelStep : ∀ τ,
            let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
            let rst := (real.fot dir sid).getD {}
            dynFotPureNet C dir (.inr (.sub sid (.inr .deliver))) (real.fot dir) =
              (.inr (.inr (.inr .ack)), Function.update (real.fot dir) sid
                (some (if st.senderMsgs.isSome && st.receiverChoice.isSome && !st.aborted then
                  { rst with delivered := true } else rst))) := fun τ => by
          dsimp only [dynFotPureNet, dynPassPureNet, routedPure_inr, fotStepBackdoor]
          rw [(hM τ).1, (hM τ).2.1, (hM τ).2.2.2.1]
          split_ifs <;> rfl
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
              refine midKernel_fot_det (.inr (.inr (.inr .ack))) (sim.setFOT dir sid st')
                (by simp [simHandleFotSub, st, hMsgs, hβ, hAbF, hDelF, hdir, hCorR, hot, hj, hk,
                  ensureABit, rIdx, hAB, st', ProbOracleComp.runWith_pure]) fun τ =>
                ⟨by rw [hDelStep τ], by
                  have hD := realOf_setFOT_flags_eq hInv dir sid st' (fun hC => absurd hC hdir)
                    (fun _ => by simpa [st', st] using hSMs.symm) rfl τ
                  simpa [hDelStep τ, st', hMsgs, hβ, hAbF, (hM τ).2.2.2.1] using hD.symm⟩
            | none =>
              have hRun : ProbOracleComp.runWith (idealPureOracle C)
                  (simHandleFotSub C (otCap κ) κ dir (.inr (.sub sid (.inr .deliver))) sim) ideal =
                  unifBool.eval.map fun v =>
                    ((.inr (.inr (.inr .ack)), (sim.setABit dir sid.otId rIdx β v).setFOT dir sid
                      { st with senderMsgs := some (msgs.setBranch β v), delivered := true }),
                      ideal) := by
                simp only [simHandleFotSub, st, hMsgs, Option.isSome_some, hβ, hAbF, Bool.not_false,
                  Bool.and_self, ↓reduceIte, hDelF, decide_eq_true hdir, hCorR, hot, hj, hk,
                  decide_true, ensureABit, rIdx, hAB]
                rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample_bind]
                simp only [ProbOracleComp.runWith_pure]
                erw [PMF.bind_pure_comp, PMF.map_comp]
                rfl
              rw [hRun, PMF.bind_map]
              simp only [Function.comp_def]
              let L := lensA (oc := otCap κ) (κ := κ) dir ⟨sid.otId, hot⟩ ⟨rIdx, hrIdx⟩ β
              let F : FullTape (otCap κ) κ → _ := fun τ =>
                let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
                let rst := (real.fot dir sid).getD {}
                ((.inr (.inr (.inr .ack)) : RoutedNetR (OTOutput Bool)
                    (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)),
                  packReal cap otCap κ C { real with
                    fot := Function.update real.fot dir
                      (Function.update (real.fot dir) sid (some { rst with delivered := true })) })
              have hPt : ∀ v τ,
                  ((.inr (.inr (.inr .ack)) : RoutedNetR (OTOutput Bool)
                      (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)),
                    packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ
                      ((sim.setABit dir sid.otId rIdx β v).setFOT dir sid
                        { st with senderMsgs := some (msgs.setBranch β v), delivered := true })
                      ideal track τ)) = F (L.set τ v) := fun v τ => by
                have hD := realOf_setFOT_flags_eq
                  (goodInv_fotSub_setABit hInv hdir hCorR hot hj hk hSMs hβ hAB v) dir sid
                  { st with senderMsgs := some (msgs.setBranch β v), delivered := true }
                  (fun hC => absurd hC hdir)
                  (fun _ => by simpa [ComOTSimState.setABit] using hSMs.symm) rfl τ
                rw [realOf_setABit_eq hot hrIdx hAB] at hD
                simpa only [F, L, rIdx, (hM (L.set τ v)).2.2.2.1] using
                  congrArg (Prod.mk _) (congrArg (packReal cap otCap κ C) hD)
              rw [show (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind _ =
                  (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map F by
                rw [← PMF.bind_pure_comp]
                exact congrArg _ (funext fun τ => by simp [F, hDelStep τ, hMsgs, hβ, hAbF]),
                show (unifBool.eval.bind fun v =>
                  (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ => _) =
                  unifBool.eval.bind fun v =>
                    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ => F (L.set τ v) by
                exact congrArg (PMF.bind unifBool.eval) (funext fun v =>
                  congrArg (fun f => PMF.map f _) (funext fun τ => hPt v τ)),
                ← L.uniform_bind_eager F]
              pmf_swap
          · have hLazyF := Bool.eq_false_iff.mpr hLazy
            refine midKernel_fot_det (.inr (.inr (.inr .ack)))
              (sim.setFOT dir sid { st with delivered := true })
              (by simp only [simHandleFotSub, st, hReady, ↓reduceIte, hLazyF, Bool.false_eq_true,
                ProbOracleComp.runWith_pure]) fun τ =>
              ⟨by rw [hDelStep τ], by
                have hD := realOf_setFOT_flags_eq hInv dir sid { st with delivered := true }
                  (fun _ => rfl) (fun _ => rfl) rfl τ
                simpa [hDelStep τ, hReady, (hM τ).2.2.2.1] using hD.symm⟩
        · have hReadyF := Bool.eq_false_iff.mpr hReady
          exact midKernel_fot_keep hInv sid (.inr (.inr (.inr .ack)))
            (by simp [simHandleFotSub, st, hReadyF, ProbOracleComp.runWith_pure]) fun τ => by
              simpa [hReadyF] using hDelStep τ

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
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle (.inr (.inr (.sub j sq)))).run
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
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle (.inr (.inr (.sub j sq)))).run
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
    (s : (comOTMidMachine cap otCap κ C).State) (hs : midInv cap otCap κ C s) :
    (midKernel cap otCap κ C s).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle q).run s₁)) =
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle q).run s)).bind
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
