/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Base
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantFrame
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSenderBase
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Base

/-!
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): Party-Port Queries

This internal proof-support module proves exact `0`-error single-step `midKernel` intertwining
for honest party-port inputs (`midKernel_step_inl`) and corrupt top-level party-port queries
(`midKernel_step_inr_inl`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Shared `qHCom` step helper -/

private theorem realSubOracle_qHCom {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C)
    (x : HComAndInput) (hcom : HComAndState) (fot : Fin 2 → ComOTSid → Option (OTState Bool)) :
    ProbOracleComp.runWith (realSubOracle C) (qHCom i x) (hcom, fot) =
      let res := hcom.stepInput i x
      PMF.pure (res.1, (res.2, fot)) := by
  unfold qHCom
  erw [ProbOracleComp.runWith_query]
  simp only [realSubOracle, hi, ↓reduceIte]
  rfl

/-! ### Individual honest party-port inputs -/

private theorem runWith_partyInput_commit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C)
    (id : ℕ) (b : Bool) (τ : FullTape (otCap κ) κ) :
    ProbOracleComp.runWith (realSubOracle C)
        (handlePartyInput (cap κ) (otCap κ) (comOTExtCap cap otCap κ) i (.commit id b)
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb)
        ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom,
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot) =
      let res := ideal.stepInput i (.commit id b)
      let real' := realOf C (cap κ) (otCap κ) κ sim res.2 track τ
      PMF.pure ((res.1, real'.hyb), (real'.hcom, real'.fot)) := by
  have hbI := hInv.bankRel i
  have hPB : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.proverBits i id =
      if id < cap κ then (ideal.hcomAnd.hcom.bank i).bits id else none := by
    simp [realOf, hi]
  by_cases hcond : id < cap κ ∧ (ideal.hcomAnd.hcom.bank i).bits id = none
  · obtain ⟨hid, hNone⟩ := hcond
    let b' : HComState := { ideal.hcomAnd.hcom.bank i with
      bits := Function.update (ideal.hcomAnd.hcom.bank i).bits id (some b) }
    let ideal' : ComOTState :=
      { ideal with
        hcomAnd :=
          { ideal.hcomAnd with hcom := ⟨Function.update ideal.hcomAnd.hcom.bank i b'⟩ } }
    have hRes : ideal.stepInput i (.commit id b) = (none, ideal') := by
      simp [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
        HCom2State.stepInput, HComState.stepSender, hbI.idealCap, hid, hNone, ideal', b']
    dsimp only
    rw [hRes]
    have hRealCap : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank i).cap =
        cap κ + otCap κ * comOTStride κ := by
      simp [realOf, realBank, hi, hbI.simCap]
    have hRealNone : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank i).bits id =
        none := by
      simp [realOf, realBank, hi, hid, hNone]
    have hIdExt : ∀ q j, ((ideal.hcomAnd.hcom.bank q).bits j).isSome = true →
        (ideal'.hcomAnd.hcom.bank q).bits j = (ideal.hcomAnd.hcom.bank q).bits j := fun q j hj => by
      by_cases hqi : q = i
      · subst hqi
        simp only [ideal', b', Function.update_self]
        exact Function.update_of_ne (fun h => by simp [h, hNone] at hj) _ _
      · simp [ideal', Function.update_of_ne hqi]
    have hChoice : ∀ s ot,
        (1 - s) ∉ C → idealChoiceBit s ot ideal' = idealChoiceBit s ot ideal := fun s ot hr => by
      unfold idealChoiceBit
      change (match (ideal.otSlots s ot).recvSub with
        | some sub => ((ideal'.hcomAnd.hcom.bank (1 - s)).bits sub.slotC).getD false
        | none => false) = _
      cases hSub : (ideal.otSlots s ot).recvSub with
      | none => rfl
      | some sub =>
        dsimp only
        by_cases hot : ot < otCap κ
        · rw [hIdExt (1 - s) sub.slotC ((hInv.recvSlot s hr ot hot).idealSubValid sub hSub).2.2]
        · simp [(hInv.outOfRangeIdle s ot (by omega)).2.2.2.2.1] at hSub
    have hTarg : ∀ s ot, s ∉ C → ∀ br, targetE s ot ideal' (track s ot) br =
        targetE s ot ideal (track s ot) br := fun s ot hs br => by
      unfold targetE
      change (let sBank := ideal'.hcomAnd.hcom.bank s
        let (m0, m1) := match (ideal.otSlots s ot).senderSub with
          | some sub => ((sBank.bits sub.slot0).getD false, (sBank.bits sub.slot1).getD false)
          | none => (false, false)
        if br == (track s ot).sDBit then (track s ot).sE0 ^^ m0 else (track s ot).sE1 ^^ m1) = _
      cases hSub : (ideal.otSlots s ot).senderSub with
      | none => rfl
      | some sub =>
        dsimp only
        by_cases hot : ot < otCap κ
        · have hv := (hInv.senderSlot s hs ot hot).idealSubValid sub hSub
          rw [hIdExt s sub.slot0 hv.2.2.2.1, hIdExt s sub.slot1 hv.2.2.2.2]
        · simp [(hInv.outOfRangeIdle s ot (by omega)).2.2.2.2.1] at hSub
    have hA : ∀ s ot, s ∉ C → ∀ r b0,
        effA C (cap κ) κ s ot sim ideal' (track s ot) (getSlotTape τ s ot) r b0 =
          effA C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r b0 := fun s ot hs =>
      effA_congr rfl (fun _ => rfl) (fun _ => hTarg s ot hs) rfl
    have hB : ∀ s ot, (1 - s) ∉ C → ∀ r,
        effB C κ s ot ideal' (track s ot) (getSlotTape τ s ot) r =
          effB C κ s ot ideal (track s ot) (getSlotTape τ s ot) r := fun s ot hr r => by
      unfold effB effU
      dsimp only
      rw [hChoice s ot hr]
    have hScr : ∀ q ∉ C, ∀ j,
        effScratchBit C (cap κ) (otCap κ) κ sim ideal' track τ q j =
          effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ q j := fun q hq _ =>
      effScratchBit_congr hq (fun s' hs' => hA s' _ hs') (fun _ _ _ => rfl) (fun _ => rfl)
        (hChoice (1 - q) _ (by rwa [fin2_sub_self]))
    have hHyb : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.setBit i id b =
        (realOf C (cap κ) (otCap κ) κ sim ideal' track τ).hyb := by
      dsimp only [realOf, ComOTHybridState.setBit]
      congr 1
      · funext p j
        by_cases hp : p = i
        · subst hp
          by_cases hj : j = id
          · subst hj
            simp [hi, hid, ideal', b']
          · by_cases hlt : j < cap κ <;> simp [hi, hlt, ideal', b', Function.update_of_ne hj]
        · simp [ideal', Function.update_of_ne hp]
      · funext s ot
        by_cases hs : s ∈ C
        · simp [realSenderPhase, hs]
        · refine (realSenderPhase_congr_mk (ideal₂ := ideal') hInv hs rfl rfl
            fun d rc cc hSub => ?_).symm
          by_cases hot : ot < otCap κ
          · have hv := (hInv.senderSlot s hs ot hot).idealSubValid _ hSub
            unfold realSenderData
            simp only [hIdExt s d.slot0 hv.2.2.2.1, hIdExt s d.slot1 hv.2.2.2.2, hA s ot hs]
          · simp [(hInv.outOfRangeIdle s ot (by omega)).2.2.2.2.1] at hSub
      · funext s ot
        by_cases hr : (1 - s) ∈ C
        · simp [realRecvPhase, hr]
        · refine (realRecvPhase_congr_mk (ideal₂ := ideal') hInv hr rfl rfl
            fun d bc yc hu wc hSub => ?_).symm
          by_cases hot : ot < otCap κ
          · obtain ⟨hY, hZ⟩ := effYZ_congr (fun hs => hA s ot hs) (fun _ _ _ _ => rfl)
              (hB s ot hr) (by unfold effU; rw [hChoice s ot hr])
            have hv := (hInv.recvSlot s hr ot hot).idealSubValid _ hSub
            unfold realRecvData effWire effU
            simp only [hIdExt (1 - s) d.slotC hv.2.2, hB s ot hr, hY, hChoice s ot hr, hZ]
          · simp [(hInv.outOfRangeIdle s ot (by omega)).2.2.2.2.1] at hSub
    have hHCom : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput i
        (.commit id b)).2 = (realOf C (cap κ) (otCap κ) κ sim ideal' track τ).hcom := by
      unfold HComAndState.stepInput HCom2State.stepInput HComState.stepSender
      dsimp only
      rw [hRealCap, hRealNone]
      simp only [show id < cap κ + otCap κ * comOTStride κ by omega, decide_true,
        Option.isNone_none, Bool.and_self, ↓reduceIte]
      dsimp only [realOf]
      rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
      refine ⟨funext fun q => ?_, rfl⟩
      by_cases hqi : q = i
      · subst hqi
        rw [Function.update_self]
        unfold realBank
        simp only [hi, ↓reduceIte, ideal', b', Function.update_self, HComState.mk.injEq,
          hbI.simCap, true_and, and_true]
        funext j
        by_cases hji : j = id
        · subst hji
          simp [hid]
        · rw [Function.update_of_ne hji]
          by_cases hj : j < cap κ
          · simp [hj, Function.update_of_ne hji]
          · simp only [hj, ↓reduceIte]
            cases (sim.simHCom.hcom.bank q).bits j
            · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
              exact (hScr q hi j).symm
      · rw [Function.update_of_ne hqi]
        exact (realBank_eq_of_bank_eq hInv rfl
          (fun _ => by simp [ideal', Function.update_of_ne hqi])
          (fun hqC j _ _ => hScr q hqC j)).symm
    have hFot : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot =
        (realOf C (cap κ) (otCap κ) κ sim ideal' track τ).fot :=
      (funext fun dir => funext fun sid =>
        realFotEntry_congr dir sid rfl (fun hd _ => hA dir sid.otId hd)
          (fun hr _ => hB dir sid.otId hr)).symm
    simp only [handlePartyInput, hPB, hid, hNone, decide_true, Option.isNone_none, Bool.and_self,
      ↓reduceIte, ProbOracleComp.runWith_bind, realSubOracle_qHCom hi, PMF.pure_bind,
      ProbOracleComp.runWith_pure]
    rw [hHyb, hHCom, hFot]
  · have hF : (decide (id < cap κ) &&
        ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.proverBits i id).isNone) = false := by
      rw [hPB]
      by_cases hid : id < cap κ
      · simp only [hid, decide_true, Bool.true_and, ↓reduceIte]
        cases h : (ideal.hcomAnd.hcom.bank i).bits id with
        | none => exact absurd ⟨hid, h⟩ hcond
        | some _ => rfl
      · simp [hid]
    have hResEq : ideal.stepInput i (.commit id b) = (none, ideal) := by
      simp only [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
        HCom2State.stepInput, HComState.stepSender, hbI.idealCap]
      have hIdF : (decide (id < cap κ) && ((ideal.hcomAnd.hcom.bank i).bits id).isNone) =
          false := by
        by_cases hid : id < cap κ
        · simp only [hid, decide_true, Bool.true_and]
          cases h : (ideal.hcomAnd.hcom.bank i).bits id with
          | none => exact absurd ⟨hid, h⟩ hcond
          | some _ => rfl
        · simp [hid]
      simp [hIdF]
    dsimp only
    rw [hResEq]
    simp only [handlePartyInput, hF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]

private theorem runWith_partyInput_openLin {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C)
    (ids : List ℕ) (τ : FullTape (otCap κ) κ) :
    ProbOracleComp.runWith (realSubOracle C)
        (handlePartyInput (cap κ) (otCap κ) (comOTExtCap cap otCap κ) i (.openLin ids)
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb)
        ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom,
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot) =
      let res := ideal.stepInput i (.openLin ids)
      let real' := realOf C (cap κ) (otCap κ) κ sim res.2 track τ
      PMF.pure ((res.1, real'.hyb), (real'.hcom, real'.fot)) := by
  have hbI := hInv.bankRel i
  by_cases hids : ids.all (· < cap κ) = true
  · let ideal' := (ideal.stepInput i (.openLin ids)).2
    have hRes1 : (ideal.stepInput i (.openLin ids)).1 = none := by
      simp only [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
        HCom2State.stepInput, HComState.stepSender]
      split_ifs <;> rfl
    have hm : ∀ x ∈ ids,
        ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank i).bits x =
          (ideal.hcomAnd.hcom.bank i).bits x := fun x hx => by
      have hlt : x < cap κ := by simpa using List.all_eq_true.mp hids x hx
      simp [realOf, realBank, hi, hlt]
    have hAllEq : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank i).allCommitted
        ids = (ideal.hcomAnd.hcom.bank i).allCommitted ids := by
      simp only [HComState.allCommitted]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun h x hx => by simpa only [hm x hx] using h x hx,
             fun h x hx => by simpa only [← hm x hx] using h x hx⟩
    have hXorEq : xorBits ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank i).bits
        ids = xorBits (ideal.hcomAnd.hcom.bank i).bits ids := by
      have hfold : ∀ (l : List ℕ) (init : Bool),
          (∀ x ∈ l, ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank i).bits x =
            (ideal.hcomAnd.hcom.bank i).bits x) →
          l.foldl (fun acc x => acc ^^
            (((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank i).bits x).getD false)
              init =
          l.foldl (fun acc x => acc ^^ ((ideal.hcomAnd.hcom.bank i).bits x).getD false) init := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons a xs ih =>
          intro init h
          simp only [List.foldl_cons, h a (List.mem_cons_self ..)]
          exact ih _ fun y hy => h y (List.mem_cons_of_mem a hy)
      exact hfold ids false hm
    have hIdBits : ∀ q, (ideal'.hcomAnd.hcom.bank q).bits = (ideal.hcomAnd.hcom.bank q).bits := by
      intro q
      by_cases hqi : q = i
      · subst hqi
        simp only [ideal', ComOTState.stepInput, ComOTState.stepHComAnd,
          HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, Function.update_self]
        split_ifs <;> rfl
      · simp only [ideal', ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
          HCom2State.stepInput, HComState.stepSender, Function.update_of_ne hqi]
    have hParts := realOf_parts_of_hcom_eq (sim₂ := sim) (ideal₂ := ideal') hInv rfl rfl rfl rfl
      rfl rfl (fun p _ j _ => congrFun (hIdBits p) j) (fun _ _ _ _ _ => rfl) τ
    have hStep : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput i
        (.openLin ids)).2 = (realOf C (cap κ) (otCap κ) κ sim ideal' track τ).hcom := by
      unfold HComAndState.stepInput HCom2State.stepInput HComState.stepSender
      dsimp only
      rw [hAllEq, hXorEq]
      dsimp only [realOf]
      rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
      refine ⟨funext fun q => ?_, rfl⟩
      by_cases hqi : q = i
      · subst hqi
        rw [Function.update_self]
        have hBk := realBank_bits_eq_of_scratch (sim₁ := sim) (sim₂ := sim) (ideal₁ := ideal)
          (ideal₂ := ideal') hi (fun j _ => congrFun (hIdBits q) j) (fun _ _ => rfl)
          (fun j hge hs => hParts.2.2 q hi j hge ((hInv.bankRel q).simBitsLt j hs))
        by_cases hall : (ideal.hcomAnd.hcom.bank q).allCommitted ids = true
        · have hIdQ : ideal'.hcomAnd.hcom.bank q = { ideal.hcomAnd.hcom.bank q with
              opened := Function.update (ideal.hcomAnd.hcom.bank q).opened ids
                (some (xorBits (ideal.hcomAnd.hcom.bank q).bits ids)) } := by
            simp [ideal', ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
              HCom2State.stepInput, HComState.stepSender, hall]
          unfold realBank
          simp only [hi, ↓reduceIte, hall, hIdQ, HComState.mk.injEq, true_and, and_true]
          refine ⟨by simpa only [realBank, hi, ↓reduceIte, hIdQ] using hBk.symm, funext fun l => ?_⟩
          by_cases hl : l = ids
          · subst hl
            simp only [Function.update_self, hids, ↓reduceIte]
          · rw [Function.update_of_ne hl, Function.update_of_ne hl]
        · have hallF := Bool.eq_false_iff.mpr hall
          have hIdQ : ideal'.hcomAnd.hcom.bank q = ideal.hcomAnd.hcom.bank q := by
            simp [ideal', ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
              HCom2State.stepInput, HComState.stepSender, hallF]
          simp only [hallF, Bool.false_eq_true, ↓reduceIte]
          exact (realBank_eq_of_bank_eq hInv rfl (fun _ => hIdQ) (fun hqC => hParts.2.2 q hqC)).symm
      · rw [Function.update_of_ne hqi]
        exact (realBank_eq_of_bank_eq hInv rfl (fun _ => by
          simp [ideal', ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
            HCom2State.stepInput, Function.update_of_ne hqi]) (fun hqC => hParts.2.2 q hqC)).symm
    dsimp only
    simp only [handlePartyInput, hids, ↓reduceIte, ProbOracleComp.runWith_bind,
      realSubOracle_qHCom hi, PMF.pure_bind, ProbOracleComp.runWith_pure, hRes1]
    rw [hParts.1.symm, hParts.2.1.symm, hStep]
  · have hAllF : (ideal.hcomAnd.hcom.bank i).allCommitted ids = false := by
      cases h : (ideal.hcomAnd.hcom.bank i).allCommitted ids
      · rfl
      · exfalso
        apply hids
        simp only [List.all_eq_true, decide_eq_true_eq]
        exact fun x hx => hbI.idealBitsLt x ((List.all_eq_true.mp h) x hx)
    have hResEq : ideal.stepInput i (.openLin ids) = (none, ideal) := by
      simp [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
        HCom2State.stepInput, HComState.stepSender, hAllF]
    have hidsF := Bool.eq_false_iff.mpr hids
    dsimp only
    rw [hResEq]
    simp only [handlePartyInput, hidsF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]

private theorem runWith_partyInput_query {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C)
    (x : ComOTInput)
    (hx : (∃ id, x = .queryCommit id) ∨ (∃ ids, x = .queryOpen ids) ∨
      (∃ a b d, x = .queryAnd a b d)) (τ : FullTape (otCap κ) κ) :
    ProbOracleComp.runWith (realSubOracle C)
        (handlePartyInput (cap κ) (otCap κ) (comOTExtCap cap otCap κ) i x
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb)
        ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom,
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot) =
      let res := ideal.stepInput i x
      let real' := realOf C (cap κ) (otCap κ) κ sim res.2 track τ
      PMF.pure ((res.1, real'.hyb), (real'.hcom, real'.fot)) := by
  have hRes2 : (ideal.stepInput i x).2 = ideal := by
    rcases hx with ⟨id, rfl⟩ | ⟨ids, rfl⟩ | ⟨idA, idB, idD, rfl⟩
    · rfl
    · rfl
    · simp only [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput]
      cases ideal.hcomAnd.andSlots (1 - i) idD with
      | verified _ _ =>
        dsimp only
        split_ifs <;> rfl
      | idle | pending _ _ | aborted => split_ifs <;> rfl
  dsimp only
  rw [hRes2]
  have hbP := hInv.bankRel (1 - i)
  have hRealAb : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank (1 - i)).aborted =
      (ideal.hcomAnd.hcom.bank (1 - i)).aborted := by
    dsimp only [realOf]
    unfold realBank
    split_ifs <;> exact hbP.abortedEq
  have hSentFalse : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank
      (1 - i)).comDelivered (comOTExtCap cap otCap κ) = false := by
    have hSimSent : (sim.simHCom.hcom.bank (1 - i)).comDelivered (comOTExtCap cap otCap κ) =
        false := by
      cases hc : (sim.simHCom.hcom.bank (1 - i)).comDelivered (comOTExtCap cap otCap κ)
      · rfl
      · exfalso
        have hlt := hbP.simBitsLt _ (hbP.comDelBits _ hc)
        unfold comOTExtCap at hlt
        omega
    dsimp only [realOf]
    unfold realBank
    split_ifs <;> exact hSimSent
  rcases hx with ⟨id, rfl⟩ | ⟨ids, rfl⟩ | ⟨idA, idB, idD, rfl⟩
  · simp only [handlePartyInput, ProbOracleComp.runWith_bind, realSubOracle_qHCom hi, PMF.pure_bind,
      ProbOracleComp.runWith_pure, HComAndState.stepInput, HCom2State.stepInput,
      HComState.stepReceiver, ComOTState.stepInput, ComOTState.stepHComAnd]
    congr 3
    by_cases hid : id < cap κ
    · have hDel : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank
          (1 - i)).comDelivered id = (ideal.hcomAnd.hcom.bank (1 - i)).comDelivered id := by
        dsimp only [realOf]
        unfold realBank
        split_ifs <;> exact hbP.comDelUser id hid
      simp only [hid, ↓reduceIte, hDel, hRealAb]
    · have hIdFalse : (ideal.hcomAnd.hcom.bank (1 - i)).comDelivered id = false := by
        cases hc : (ideal.hcomAnd.hcom.bank (1 - i)).comDelivered id
        · rfl
        · exact absurd (hbP.idealBitsLt id (hbP.idealComDelBits id hc)) hid
      simp only [hid, ↓reduceIte, hSentFalse, hIdFalse, Bool.false_eq_true, hRealAb]
  · simp only [handlePartyInput]
    by_cases hids : ids.all (· < cap κ) = true
    · simp only [hids, ↓reduceIte]
      erw [ProbOracleComp.runWith_bind]
      rw [realSubOracle_qHCom hi, PMF.pure_bind]
      simp only [ProbOracleComp.runWith_pure, HComAndState.stepInput, HCom2State.stepInput,
        HComState.stepReceiver, ComOTState.stepInput, ComOTState.stepHComAnd]
      have hDel : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank
          (1 - i)).openDelivered ids = (ideal.hcomAnd.hcom.bank (1 - i)).openDelivered ids := by
        dsimp only [realOf]
        unfold realBank
        split_ifs <;> exact hbP.openDelUser ids hids
      have hOp : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank (1 - i)).opened
          ids = (ideal.hcomAnd.hcom.bank (1 - i)).opened ids := by
        dsimp only [realOf]
        unfold realBank
        by_cases hpC : (1 - i) ∈ C
        · simp [hpC, hbP.corruptOpened hpC ids hids]
        · simp only [hpC, hids, ↓reduceIte]
      congr 3
      rw [hDel, hOp, hRealAb]
    · have hidsF := Bool.eq_false_iff.mpr hids
      simp only [hidsF, Bool.false_eq_true, ↓reduceIte]
      erw [ProbOracleComp.runWith_bind]
      rw [realSubOracle_qHCom hi, PMF.pure_bind]
      simp only [ProbOracleComp.runWith_pure, HComAndState.stepInput, HCom2State.stepInput,
        HComState.stepReceiver, ComOTState.stepInput, ComOTState.stepHComAnd]
      have hIdFalse : (ideal.hcomAnd.hcom.bank (1 - i)).openDelivered ids = false := by
        cases hc : (ideal.hcomAnd.hcom.bank (1 - i)).openDelivered ids
        · rfl
        · exfalso
          apply hids
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hbP.idealOpenDelOpened ids hc)
          have hall := (hbP.idealOpenedXor ids v hv).1
          simp only [List.all_eq_true, decide_eq_true_eq]
          exact fun x hx => hbP.idealBitsLt x ((List.all_eq_true.mp hall) x hx)
      congr 3
      simp only [hSentFalse, hIdFalse, Bool.false_eq_true, ↓reduceIte, hRealAb]
  · simp only [handlePartyInput, ComOTState.stepInput, ComOTState.stepHComAnd, hbP.idealCap]
    by_cases hlt : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ)) = true
    · simp only [hlt, ↓reduceIte]
      erw [ProbOracleComp.runWith_bind]
      rw [realSubOracle_qHCom hi, PMF.pure_bind]
      simp only [ProbOracleComp.runWith_pure]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
      obtain ⟨⟨hA, hB⟩, hD⟩ := hlt
      have hStep2 : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput i
          (.queryAnd idA idB idD)).2 = (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom := by
        simp only [HComAndState.stepInput]
        cases (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andSlots (1 - i) idD with
        | verified _ _ =>
          dsimp only
          split_ifs <;> rfl
        | idle | pending _ _ | aborted => rfl
      have hStep1 : Option.map HComAndOutput.toComOT
          ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput i
            (.queryAnd idA idB idD)).1 =
          Option.map HComAndOutput.toComOT
            (ideal.hcomAnd.stepInput i (.queryAnd idA idB idD)).1 := by
        simp only [HComAndState.stepInput, hRealAb]
        by_cases hpC : (1 - i) ∈ C
        · have hRealA : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andSlots (1 - i) idD =
              sim.simHCom.andSlots (1 - i) idD := by simp [realOf, hpC]
          rcases hbP.corruptAndUser hpC idD hD with ⟨hEq, _⟩ | ⟨hIdIdle, a', b', hNotLt, hDisj⟩
          · rw [hRealA, hEq]
            cases ideal.hcomAnd.andSlots (1 - i) idD with
            | verified _ _ =>
              dsimp only
              split_ifs <;> rfl
            | idle | pending _ _ | aborted => rfl
          · rw [hRealA, hIdIdle]
            rcases hDisj with hP | hV
            · rw [hP]
            · have hNe : (decide (a' = idA) && decide (b' = idB)) = false := by
                rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
                by_cases ha' : a' = idA
                · exact Or.inr fun hb' => hNotLt ⟨ha' ▸ hA, hb' ▸ hB⟩
                · exact Or.inl ha'
              rw [hV]
              dsimp only
              rw [hNe]
              simp only [Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> rfl
        · have hRealA : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andSlots (1 - i) idD =
              ideal.hcomAnd.andSlots (1 - i) idD := by simp [realOf, hpC, hD]
          rw [hRealA]
          cases ideal.hcomAnd.andSlots (1 - i) idD with
          | verified _ _ =>
            dsimp only
            split_ifs <;> rfl
          | idle | pending _ _ | aborted => rfl
      rw [hStep1, hStep2]
    · have hltF := Bool.eq_false_iff.mpr hlt
      simp only [hltF, Bool.false_eq_true, ↓reduceIte]
      erw [ProbOracleComp.runWith_bind]
      rw [realSubOracle_qHCom hi, PMF.pure_bind]
      simp only [ProbOracleComp.runWith_pure, HComAndState.stepInput, HCom2State.stepInput,
        HComState.stepReceiver]
      congr 3
      rw [hSentFalse, hRealAb]
      cases (ideal.hcomAnd.hcom.bank (1 - i)).aborted <;> rfl

private theorem runWith_partyInput_proveAnd {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C)
    (idA idB idD : ℕ) (τ : FullTape (otCap κ) κ) :
    ProbOracleComp.runWith (realSubOracle C)
        (handlePartyInput (cap κ) (otCap κ) (comOTExtCap cap otCap κ) i
          (.proveAnd idA idB idD) (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb)
        ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom,
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot) =
      let res := ideal.stepInput i (.proveAnd idA idB idD)
      let real' := realOf C (cap κ) (otCap κ) κ sim res.2 track τ
      PMF.pure ((res.1, real'.hyb), (real'.hcom, real'.fot)) := by
  have hbI := hInv.bankRel i
  by_cases hlt : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ)) = true
  · have hlt' := hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt'
    obtain ⟨⟨hA, hB⟩, hD⟩ := hlt'
    have hSlotEq : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andSlots i idD =
        ideal.hcomAnd.andSlots i idD := by simp [realOf, hi, hD]
    have hHoldsEq : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andHolds i idA idB idD =
        ideal.hcomAnd.andHolds i idA idB idD := by
      simp [HComAndState.andHolds, bitsAndHolds, realOf, realBank, hi, hA, hB, hD]
    by_cases hFire : (decide (ideal.hcomAnd.andSlots i idD = .idle) &&
        ideal.hcomAnd.andHolds i idA idB idD) = true
    · let ideal' : ComOTState :=
        { ideal with hcomAnd := ideal.hcomAnd.setAnd i idD (.pending idA idB) }
      have hRes : ideal.stepInput i (.proveAnd idA idB idD) = (none, ideal') := by
        simp [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput, hFire, ideal']
      dsimp only
      rw [hRes]
      have hHCom : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput i
          (.proveAnd idA idB idD)).2 = (realOf C (cap κ) (otCap κ) κ sim ideal' track τ).hcom := by
        dsimp only [HComAndState.stepInput]
        rw [hSlotEq, hHoldsEq]
        simp only [hFire, ↓reduceIte]
        dsimp only [realOf, HComAndState.setAnd]
        rw [HComAndState.mk.injEq]
        refine ⟨rfl, funext fun p => funext fun d' => ?_⟩
        by_cases hpd : p = i ∧ d' = idD
        · rcases hpd with ⟨rfl, rfl⟩
          simp [HComAndState.setAnd, hi, hD, ideal']
        · have h1 : ∀ f : Fin 2 → ℕ → AndSlotState,
              Function.update f i (Function.update (f i) idD (.pending idA idB)) p d' = f p d' :=
            fun f => update₂_of_ne f i p idD d' _ (not_and_or.mp hpd)
          simp [HComAndState.setAnd, ideal', h1]
      simp only [handlePartyInput, hlt, ↓reduceIte, ProbOracleComp.runWith_bind,
        realSubOracle_qHCom hi, PMF.pure_bind, ProbOracleComp.runWith_pure]
      rw [hHCom]
      rfl
    · have hFireF := Bool.eq_false_iff.mpr hFire
      have hRes : ideal.stepInput i (.proveAnd idA idB idD) = (none, ideal) := by
        simp [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput, hFireF]
      dsimp only
      rw [hRes]
      have hHCom : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput i
          (.proveAnd idA idB idD)).2 = (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom := by
        dsimp only [HComAndState.stepInput]
        rw [hSlotEq, hHoldsEq]
        simp only [hFireF, Bool.false_eq_true, ↓reduceIte]
      simp only [handlePartyInput, hlt, ↓reduceIte, ProbOracleComp.runWith_bind,
        realSubOracle_qHCom hi, PMF.pure_bind, ProbOracleComp.runWith_pure]
      rw [hHCom]
  · have hHoldsF : ideal.hcomAnd.andHolds i idA idB idD = false := by
      unfold HComAndState.andHolds bitsAndHolds
      cases h1 : (ideal.hcomAnd.hcom.bank i).bits idA <;>
        cases h2 : (ideal.hcomAnd.hcom.bank i).bits idB <;>
        cases h3 : (ideal.hcomAnd.hcom.bank i).bits idD <;> try rfl
      exfalso
      apply hlt
      simp [hbI.idealBitsLt idA (by simp [h1]), hbI.idealBitsLt idB (by simp [h2]),
        hbI.idealBitsLt idD (by simp [h3])]
    have hResEq : ideal.stepInput i (.proveAnd idA idB idD) = (none, ideal) := by
      simp [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput, hHoldsF]
    have hltF := Bool.eq_false_iff.mpr hlt
    dsimp only
    rw [hResEq]
    simp only [handlePartyInput, hltF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]

private theorem runWith_partyInput_comOTSend {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C)
    (otId slot0 slot1 slotOut : ℕ) (τ : FullTape (otCap κ) κ) :
    ProbOracleComp.runWith (realSubOracle C)
        (handlePartyInput (cap κ) (otCap κ) (comOTExtCap cap otCap κ) i
          (.comOTSend otId slot0 slot1 slotOut)
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb)
        ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom,
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot) =
      let res := ideal.stepInput i (.comOTSend otId slot0 slot1 slotOut)
      let real' := realOf C (cap κ) (otCap κ) κ sim res.2 track τ
      PMF.pure ((res.1, real'.hyb), (real'.hcom, real'.fot)) := by
  have hbI := hInv.bankRel i
  by_cases hlt : (decide (otId < otCap κ) && decide (slot0 < cap κ) && decide (slot1 < cap κ) &&
      decide (slotOut < cap κ)) = true
  · have hlt' := hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt'
    obtain ⟨⟨⟨hot, hs0⟩, hs1⟩, hsOut⟩ := hlt'
    have hS0 := hInv.senderSlot i hi otId hot
    have hPB0 : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.proverBits i slot0 =
        (ideal.hcomAnd.hcom.bank i).bits slot0 := by simp [realOf, hi, hs0]
    have hPB1 : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.proverBits i slot1 =
        (ideal.hcomAnd.hcom.bank i).bits slot1 := by simp [realOf, hi, hs1]
    by_cases hFire : (ideal.otSlots i otId).senderSub = none ∧
        ((ideal.hcomAnd.hcom.bank i).bits slot0).isSome = true ∧
        ((ideal.hcomAnd.hcom.bank i).bits slot1).isSome = true
    · obtain ⟨hSubNone, hb0S, hb1S⟩ := hFire
      obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hb0S
      obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp hb1S
      have hIdle0 : sim.simSender i otId = .idle :=
        hS0.idleIff.mpr (Option.eq_none_iff_forall_ne_some.mpr fun _ ha => by
          simpa [hSubNone] using (hS0.annMatch _ ha).1)
      have hRealPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.senderPhase i otId =
          .idle := by simp [realOf, realSenderPhase, hi, hIdle0, hSubNone]
      have hAl1 : (track i otId).sOpenedAlign = 1 := by simpa [hIdle0] using hS0.sOpenedAlignEq
      have hEF : (track i otId).sOpenedE = false := by simpa [hIdle0] using hS0.sOpenedEEq
      let ideal' := ideal.setOT i otId
        { ideal.otSlots i otId with senderSub := some ⟨slot0, slot1, slotOut⟩ }
      have hResEq : ideal.stepInput i (.comOTSend otId slot0 slot1 slotOut) = (none, ideal') := by
        simp [ComOTState.stepInput, ideal', hInv.otCapEq, hbI.idealCap, hot, hs0, hs1, hsOut,
          hSubNone, hb0, hb1]
      dsimp only
      rw [hResEq]
      have hA : ∀ s ot r b',
          effA C (cap κ) κ s ot sim ideal' (track s ot) (getSlotTape τ s ot) r b' =
            effA C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r b' :=
          fun s ot r b' => by
        by_cases hEq : s = i ∧ ot = otId
        · rcases hEq with ⟨rfl, rfl⟩
          rw [effA_eq_rawA_of_before_align (by omega) hEF,
            effA_eq_rawA_of_before_align (by omega) hEF]
        · refine effA_congr rfl (fun _ => rfl) (fun _ br => ?_) rfl r b'
          have hOT := setOT_ne ideal i s otId ot
            { ideal.otSlots i otId with senderSub := some ⟨slot0, slot1, slotOut⟩ }
            (not_and_or.mp hEq)
          unfold targetE
          rw [hOT]
          rfl
      have hOTR : ∀ s ot, (ideal'.otSlots s ot).recvSub = (ideal.otSlots s ot).recvSub ∧
          (ideal'.otSlots s ot).outputBit = (ideal.otSlots s ot).outputBit := fun s ot => by
        by_cases hEq : s = i ∧ ot = otId
        · rcases hEq with ⟨rfl, rfl⟩
          simp [ideal', ComOTState.setOT]
        · rw [setOT_ne ideal i s otId ot _ (not_and_or.mp hEq)]
          exact ⟨rfl, rfl⟩
      have hChoice : ∀ s ot, idealChoiceBit s ot ideal' = idealChoiceBit s ot ideal :=
        fun s ot => by
          unfold idealChoiceBit
          rw [(hOTR s ot).1]
          rfl
      have hB : ∀ s ot r, effB C κ s ot ideal' (track s ot) (getSlotTape τ s ot) r =
          effB C κ s ot ideal (track s ot) (getSlotTape τ s ot) r := fun s ot r => by
        unfold effB effU
        dsimp only
        rw [hChoice s ot]
      have hHyb : (realOf C (cap κ) (otCap κ) κ sim ideal' track τ).hyb =
          ({ (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb with
              senderAnn := Function.update
                (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.senderAnn i
                (Function.update
                  ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.senderAnn i) otId
                  (some ⟨slot0, slot1, slotOut⟩)) }).setSender
            i otId (.rotSend { slot0, slot1, slotOut, b0, b1 } 0) := by
        dsimp only [realOf, ComOTHybridState.setSender]
        rw [ComOTHybridState.mk.injEq]
        refine ⟨rfl, ?_, funext fun s => funext fun ot => by simp [(hOTR s ot).1], rfl, ?_, ?_⟩
        · funext s ot
          by_cases hs' : s = i
          · subst hs'
            by_cases hot' : ot = otId
            · subst hot'
              simp [hi, ideal', ComOTState.setOT]
            · simp [hi, ideal', ComOTState.setOT, Function.update_of_ne hot']
          · simp [ideal', ComOTState.setOT, Function.update_of_ne hs']
        · funext s ot
          by_cases hEq : s = i ∧ ot = otId
          · rcases hEq with ⟨rfl, rfl⟩
            simp [realSenderPhase, realSenderData, hi, hIdle0, ideal', ComOTState.setOT, hb0, hb1]
          · have hne := not_and_or.mp hEq
            have hOT : ideal'.otSlots s ot = ideal.otSlots s ot :=
              setOT_ne ideal i s otId ot _ hne
            have hHCom' : ideal'.hcomAnd = ideal.hcomAnd := rfl
            rw [update₂_of_ne _ i s otId ot _ hne]
            unfold realSenderPhase realSenderData
            dsimp only
            simp only [hOT, hHCom', hA]
        · funext s ot
          have hU : effU s ot ideal' (track s ot) (getSlotTape τ s ot) =
              effU s ot ideal (track s ot) (getSlotTape τ s ot) := by
            unfold effU
            rw [hChoice s ot]
          obtain ⟨hY, hZ⟩ := effYZ_congr (fun _ => hA s ot) (fun _ _ _ _ => rfl) (hB s ot) hU
          unfold realRecvPhase realRecvData effWire
          dsimp only
          simp only [(hOTR s ot).1, (hOTR s ot).2, hB s ot, hY, hU, hZ]
          rfl
      have hHCom : (realOf C (cap κ) (otCap κ) κ sim ideal' track τ).hcom =
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom := by
        dsimp only [realOf]
        rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
        refine ⟨funext fun p => realBank_eq_of_bank_eq hInv rfl (fun _ => rfl) fun hpC _ _ _ =>
          effScratchBit_congr hpC (fun s' _ => hA s' _) (fun _ _ _ => rfl) (fun _ => rfl)
            (hChoice _ _), rfl⟩
      have hFot : (realOf C (cap κ) (otCap κ) κ sim ideal' track τ).fot =
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot :=
        funext fun dir => funext fun sid =>
          realFotEntry_congr dir sid rfl (fun _ _ => hA dir sid.otId) (fun _ _ => hB dir sid.otId)
      simp only [handlePartyInput, hlt, ↓reduceIte, hRealPh, hPB0, hPB1, hb0, hb1,
        ProbOracleComp.runWith_pure]
      rw [hHyb, hHCom, hFot]
    · have hIdEq : ideal.stepInput i (.comOTSend otId slot0 slot1 slotOut) = (none, ideal) := by
        simp only [ComOTState.stepInput, hInv.otCapEq, hbI.idealCap, hot, hs0, hs1, hsOut,
          decide_true, Bool.and_self, Bool.true_and]
        have hF : ((ideal.otSlots i otId).senderSub.isNone &&
            ((ideal.hcomAnd.hcom.bank i).bits slot0).isSome &&
            ((ideal.hcomAnd.hcom.bank i).bits slot1).isSome) = false := by
          cases hSub : (ideal.otSlots i otId).senderSub <;>
            cases h0 : (ideal.hcomAnd.hcom.bank i).bits slot0 <;>
            cases h1 : (ideal.hcomAnd.hcom.bank i).bits slot1 <;>
            first | rfl | exact absurd ⟨hSub, by simp [h0], by simp [h1]⟩ hFire
        simp [hF]
      dsimp only
      rw [hIdEq]
      simp only [handlePartyInput, hlt, ↓reduceIte, hPB0, hPB1]
      cases hPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.senderPhase i otId <;>
        cases h0 : (ideal.hcomAnd.hcom.bank i).bits slot0 <;>
        cases h1 : (ideal.hcomAnd.hcom.bank i).bits slot1 <;>
        try exact ProbOracleComp.runWith_pure _ _ _
      exfalso
      apply hFire
      refine ⟨?_, by simp [h0], by simp [h1]⟩
      dsimp only [realOf, realSenderPhase] at hPh
      simp only [hi, ↓reduceIte] at hPh
      cases hs : sim.simSender i otId <;> simp only [hs] at hPh
      · cases hSub : (ideal.otSlots i otId).senderSub <;> simp [hSub] at hPh ⊢
      all_goals cases hPh
  · have hF := Bool.eq_false_iff.mpr hlt
    have hIdEq : ideal.stepInput i (.comOTSend otId slot0 slot1 slotOut) = (none, ideal) := by
      simp only [ComOTState.stepInput, hInv.otCapEq, hbI.idealCap,
        hF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    dsimp only
    rw [hIdEq]
    simp only [handlePartyInput, hF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]

private theorem runWith_partyInput_comOTRecv {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C)
    (otId slotC slotOut : ℕ) (τ : FullTape (otCap κ) κ) :
    ProbOracleComp.runWith (realSubOracle C)
        (handlePartyInput (cap κ) (otCap κ) (comOTExtCap cap otCap κ) i
          (.comOTRecv otId slotC slotOut)
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb)
        ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom,
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot) =
      let res := ideal.stepInput i (.comOTRecv otId slotC slotOut)
      let real' := realOf C (cap κ) (otCap κ) κ sim res.2 track τ
      PMF.pure ((res.1, real'.hyb), (real'.hcom, real'.fot)) := by
  let sender := 1 - i
  have hr : (1 - sender) ∉ C := by rwa [fin2_sub_self]
  have hbI := hInv.bankRel i
  by_cases hlt : (decide (otId < otCap κ) && decide (slotC < cap κ) &&
      decide (slotOut < cap κ)) = true
  · have hlt' := hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt'
    obtain ⟨⟨hot, hsC⟩, hsOut⟩ := hlt'
    have hR0 := hInv.recvSlot sender hr otId hot
    have hPBC : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.proverBits i slotC =
        (ideal.hcomAnd.hcom.bank i).bits slotC := by simp [realOf, hi, hsC]
    by_cases hFire : (ideal.otSlots sender otId).recvSub = none ∧
        ((ideal.hcomAnd.hcom.bank i).bits slotC).isSome = true
    · obtain ⟨hSubNone, hcS⟩ := hFire
      obtain ⟨cBit, hcBit⟩ := Option.isSome_iff_exists.mp hcS
      have hIdle0 : sim.simRecv sender otId = .idle :=
        hR0.idleIff.mpr (Option.eq_none_iff_forall_ne_some.mpr fun _ ha => by
          simpa [hSubNone] using (hR0.annMatch _ ha).1)
      have hRealPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvPhase sender otId =
          .idle := by simp [realOf, realRecvPhase, hr, hIdle0, hSubNone]
      have hDF : (track sender otId).rOpenedD = false := by simpa [hIdle0] using hR0.rOpenedDEq
      let ideal' := ideal.setOT sender otId
        { ideal.otSlots sender otId with recvSub := some ⟨slotC, slotOut⟩ }
      have hResEq : ideal.stepInput i (.comOTRecv otId slotC slotOut) = (none, ideal') := by
        simp [ComOTState.stepInput, ideal', sender, hInv.otCapEq, hbI.idealCap, hot, hsC, hsOut,
          hSubNone, hcBit]
      dsimp only
      rw [hResEq]
      have hOTS : ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub :=
        fun s ot => by
          by_cases hEq : s = sender ∧ ot = otId
          · rcases hEq with ⟨rfl, rfl⟩
            simp [ideal', ComOTState.setOT]
          · rw [setOT_ne ideal sender s otId ot _ (not_and_or.mp hEq)]
      have hU : ∀ s ot, effU s ot ideal' (track s ot) (getSlotTape τ s ot) =
          effU s ot ideal (track s ot) (getSlotTape τ s ot) := fun s ot => by
        by_cases hEq : s = sender ∧ ot = otId
        · rcases hEq with ⟨rfl, rfl⟩
          simp [effU, hDF]
        · have hOT := setOT_ne ideal sender s otId ot
            { ideal.otSlots sender otId with recvSub := some ⟨slotC, slotOut⟩ } (not_and_or.mp hEq)
          unfold effU idealChoiceBit
          dsimp only [ideal']
          rw [hOT]
          rfl
      have hA : ∀ s ot r b',
          effA C (cap κ) κ s ot sim ideal' (track s ot) (getSlotTape τ s ot) r b' =
            effA C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r b' := fun s ot =>
        effA_congr rfl (fun _ => rfl) (fun _ br => by unfold targetE; rw [hOTS s ot]; rfl) rfl
      have hB : ∀ s ot r, effB C κ s ot ideal' (track s ot) (getSlotTape τ s ot) r =
          effB C κ s ot ideal (track s ot) (getSlotTape τ s ot) r := fun s ot r => by
        unfold effB
        dsimp only
        rw [hU s ot]
      have hYZ : ∀ s ot,
          (∀ r, effY C (cap κ) κ s ot sim ideal' (track s ot) (getSlotTape τ s ot) r =
            effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r) ∧
          effZ C (cap κ) κ s ot sim ideal' (track s ot) (getSlotTape τ s ot) =
            effZ C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) := fun s ot =>
        effYZ_congr (fun _ => hA s ot) (fun _ _ _ _ => rfl) (hB s ot) (hU s ot)
      have hHyb : (realOf C (cap κ) (otCap κ) κ sim ideal' track τ).hyb =
          ({ (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb with
              recvAnn := Function.update
                (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvAnn sender
                (Function.update
                  ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvAnn sender) otId
                  (some ⟨slotC, slotOut⟩)) }).setRecv
            sender otId (.rotChoose { slotC, slotOut, cBit } 0) := by
        dsimp only [realOf, ComOTHybridState.setRecv]
        rw [ComOTHybridState.mk.injEq]
        refine ⟨rfl, funext fun s => funext fun ot => by simp [hOTS s ot], ?_, rfl, ?_, ?_⟩
        · funext s ot
          by_cases hs' : s = sender
          · subst hs'
            by_cases hot' : ot = otId
            · subst hot'
              simp [hr, ideal', ComOTState.setOT]
            · simp [hr, ideal', ComOTState.setOT, Function.update_of_ne hot']
          · simp [ideal', ComOTState.setOT, Function.update_of_ne hs']
        · funext s ot
          unfold realSenderPhase realSenderData
          dsimp only
          simp only [hOTS s ot, hA]
          rfl
        · funext s ot
          by_cases hEq : s = sender ∧ ot = otId
          · rcases hEq with ⟨rfl, rfl⟩
            have hSub : 1 - sender = i := fin2_sub_self i
            simp [realRecvPhase, realRecvData, hi, hIdle0, ideal', ComOTState.setOT, hSub, hcBit]
          · have hne := not_and_or.mp hEq
            have hOT : ideal'.otSlots s ot = ideal.otSlots s ot :=
              setOT_ne ideal sender s otId ot _ hne
            have hHCom' : ideal'.hcomAnd = ideal.hcomAnd := rfl
            rw [update₂_of_ne _ sender s otId ot _ hne]
            unfold realRecvPhase realRecvData effWire
            dsimp only
            simp only [hOT, hHCom', hB s ot, (hYZ s ot).1, hU s ot, (hYZ s ot).2]
      have hHCom : (realOf C (cap κ) (otCap κ) κ sim ideal' track τ).hcom =
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom := by
        dsimp only [realOf]
        rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
        refine ⟨funext fun p => realBank_eq_of_bank_eq hInv rfl (fun _ => rfl) fun _ j _ _ => by
          unfold effScratchBit effScratchOff
          dsimp only
          split_ifs
          · exact hA ..
          · rfl
          · exact hB ..
          · exact (hYZ ..).1 _
          · exact hU ..
          · exact congrFun (hYZ ..).2 _
          · unfold effWire
            rw [(hYZ ..).2], rfl⟩
      have hFot : (realOf C (cap κ) (otCap κ) κ sim ideal' track τ).fot =
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot :=
        funext fun dir => funext fun sid =>
          realFotEntry_congr dir sid rfl (fun _ _ => hA dir sid.otId) (fun _ _ => hB dir sid.otId)
      dsimp only [sender] at hRealPh hHyb
      simp only [handlePartyInput, hlt, ↓reduceIte, hRealPh, hPBC, hcBit,
        ProbOracleComp.runWith_pure]
      rw [hHyb, hHCom, hFot]
    · have hIdEq : ideal.stepInput i (.comOTRecv otId slotC slotOut) = (none, ideal) := by
        simp only [ComOTState.stepInput, hInv.otCapEq, hbI.idealCap, hot, hsC, hsOut,
          decide_true, Bool.and_self, Bool.true_and]
        have hF : ((ideal.otSlots (1 - i) otId).recvSub.isNone &&
            ((ideal.hcomAnd.hcom.bank i).bits slotC).isSome) = false := by
          cases hSub : (ideal.otSlots (1 - i) otId).recvSub <;>
            cases h0 : (ideal.hcomAnd.hcom.bank i).bits slotC <;>
            first | rfl | exact absurd ⟨hSub, by simp [h0]⟩ hFire
        simp [hF]
      dsimp only
      rw [hIdEq]
      simp only [handlePartyInput, hlt, ↓reduceIte, hPBC]
      cases hPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvPhase sender otId <;>
        cases h0 : (ideal.hcomAnd.hcom.bank i).bits slotC <;>
        try exact ProbOracleComp.runWith_pure _ _ _
      exfalso
      apply hFire
      refine ⟨?_, by simp [h0]⟩
      dsimp only [realOf, realRecvPhase] at hPh
      simp only [hr, ↓reduceIte] at hPh
      cases hs : sim.simRecv sender otId <;> simp only [hs] at hPh
      · cases hSub : (ideal.otSlots sender otId).recvSub <;> simp [hSub] at hPh ⊢
      all_goals cases hPh
  · have hF := Bool.eq_false_iff.mpr hlt
    have hIdEq : ideal.stepInput i (.comOTRecv otId slotC slotOut) = (none, ideal) := by
      simp only [ComOTState.stepInput, hInv.otCapEq, hbI.idealCap,
        hF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    dsimp only
    rw [hIdEq]
    simp only [handlePartyInput, hF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]

private theorem runWith_partyInput_queryOT {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∉ C)
    (sender : Fin 2) (otId : ℕ) (τ : FullTape (otCap κ) κ) :
    ProbOracleComp.runWith (realSubOracle C)
        (handlePartyInput (cap κ) (otCap κ) (comOTExtCap cap otCap κ) i
          (.queryOT sender otId) (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb)
        ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom,
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot) =
      let res := ideal.stepInput i (.queryOT sender otId)
      let real' := realOf C (cap κ) (otCap κ) κ sim res.2 track τ
      PMF.pure ((res.1, real'.hyb), (real'.hcom, real'.fot)) := by
  have hRes2 : (ideal.stepInput i (.queryOT sender otId)).2 = ideal := by
    simp only [ComOTState.stepInput]
    split_ifs <;>
      cases (ideal.otSlots sender otId).senderSub <;>
      cases (ideal.otSlots sender otId).recvSub <;>
      cases (ideal.otSlots sender otId).outputBit <;> rfl
  dsimp only
  rw [hRes2]
  simp only [handlePartyInput, ComOTState.stepInput]
  by_cases his : i = sender
  · subst his
    simp only [↓reduceIte]
    by_cases hot : otId < otCap κ
    · have hS := hInv.senderSlot i hi otId hot
      cases hDel : (ideal.otSlots i otId).senderDelivered with
      | true =>
        obtain ⟨sSub, hsSub⟩ := Option.isSome_iff_exists.mp (hS.delHasSub hDel).1
        obtain ⟨rSub, hrSub⟩ := Option.isSome_iff_exists.mp (hS.delHasSub hDel).2
        have hDone : sim.simSender i otId = .done rSub.slotC sSub.slotOut :=
          (hS.doneIff rSub.slotC sSub.slotOut).mpr ⟨hDel, ⟨sSub, hsSub, rfl⟩, ⟨rSub, hrSub, rfl⟩⟩
        simp [realOf, realSenderPhase, hi, hDone, hsSub, hrSub, ProbOracleComp.runWith_pure]
      | false =>
        cases hAb : (ideal.otSlots i otId).senderAborted with
        | true =>
          have hAbS := hS.abortedIff.mpr hAb
          simp [realOf, realSenderPhase, hi, hAbS, ProbOracleComp.runWith_pure]
        | false =>
          have hNotDone : ∀ sc sl, sim.simSender i otId ≠ .done sc sl := fun sc sl h => by
            simpa [hDel] using ((hS.doneIff sc sl).mp h).1
          have hNotAb : sim.simSender i otId ≠ .aborted := fun h => by
            simpa [hAb] using hS.abortedIff.mp h
          dsimp only [realOf, realSenderPhase]
          simp only [hi, ↓reduceIte]
          cases hph : sim.simSender i otId with
          | done sc sl => exact absurd hph (hNotDone sc sl)
          | aborted => exact absurd hph hNotAb
          | idle =>
            cases (ideal.otSlots i otId).senderSub <;> exact ProbOracleComp.runWith_pure _ _ _
          | _ => exact ProbOracleComp.runWith_pure _ _ _
    · have ho := hInv.outOfRangeIdle i otId (by omega)
      simp [realOf, realSenderPhase, hi, ho.1, ho.2.2.2.2.1, ProbOracleComp.runWith_pure]
  · simp only [his, ↓reduceIte]
    have hiEq : i = 1 - sender := by fin_cases i <;> fin_cases sender <;> simp_all
    have hr : (1 - sender) ∉ C := hiEq ▸ hi
    by_cases hot : otId < otCap κ
    · have hR := hInv.recvSlot sender hr otId hot
      cases hDel : (ideal.otSlots sender otId).recvDelivered with
      | true =>
        obtain ⟨sSub, hsSub⟩ := Option.isSome_iff_exists.mp (hR.delHasSub hDel).1
        obtain ⟨rSub, hrSub⟩ := Option.isSome_iff_exists.mp (hR.delHasSub hDel).2
        have hDone : sim.simRecv sender otId = .done sSub.slot0 sSub.slot1 rSub.slotOut :=
          (hR.doneIff sSub.slot0 sSub.slot1 rSub.slotOut).mpr
            ⟨hDel, ⟨sSub, hsSub, rfl, rfl⟩, ⟨rSub, hrSub, rfl⟩⟩
        obtain ⟨z, hz⟩ := hR.doneHasOut sSub.slot0 sSub.slot1 rSub.slotOut hDone
        simp [realOf, realRecvPhase, hr, hDone, hsSub, hrSub, hz, ProbOracleComp.runWith_pure]
      | false =>
        cases hAb : (ideal.otSlots sender otId).recvAborted with
        | true =>
          have hAbR := hR.abortedIff.mpr hAb
          simp [realOf, realRecvPhase, hr, hAbR, ProbOracleComp.runWith_pure]
        | false =>
          have hNotDone : ∀ s0 s1 sl, sim.simRecv sender otId ≠ .done s0 s1 sl :=
            fun s0 s1 sl h => by simpa [hDel] using ((hR.doneIff s0 s1 sl).mp h).1
          have hNotAb : sim.simRecv sender otId ≠ .aborted := fun h => by
            simpa [hAb] using hR.abortedIff.mp h
          dsimp only [realOf, realRecvPhase]
          simp only [hr, ↓reduceIte]
          cases hph : sim.simRecv sender otId with
          | done s0 s1 sl => exact absurd hph (hNotDone s0 s1 sl)
          | aborted => exact absurd hph hNotAb
          | idle =>
            cases (ideal.otSlots sender otId).recvSub <;> exact ProbOracleComp.runWith_pure _ _ _
          | _ => exact ProbOracleComp.runWith_pure _ _ _
    · have ho := hInv.outOfRangeIdle sender otId (by omega)
      simp [realOf, realRecvPhase, hr, ho.2.1, ho.2.2.2.2.1, ProbOracleComp.runWith_pure]

/-! ### Top-level party-port intertwining theorems -/

/-- Exact `0`-error single-step `midKernel` intertwining on honest party-port inputs. -/
theorem midKernel_step_inl (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : ComOTInput) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s) :
    (midKernel cap otCap κ C s).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle (.inl (i, x))).run s₁)) =
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle (.inl (i, x))).run s)).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  rcases s with ⟨sim, ideal, track⟩ | real
  swap
  · exact midKernel_bind_midHandle_escaped cap otCap κ C _ real
  have hInv : GoodInv C cap otCap κ sim ideal track := hs
  dsimp only [midKernel, comOTMidMachine, StateT.run]
  rw [PMF.bind_map]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, Machine.closeEval_pure, PMF.pure_bind, PMF.map_comp]
    rw [← PMF.bind_pure_comp]; congr 1; funext τ
    dsimp only [Function.comp_apply]
    have h1 := closeEval_real_inl cap otCap κ C i x (realOf C (cap κ) (otCap κ) κ sim ideal track τ)
    simp only [hi, ↓reduceIte] at h1; exact h1
  · simp only [hi, ↓reduceIte, Machine.closeEval_pure, PMF.pure_bind, PMF.map_comp]
    have hpt : ∀ τ : FullTape (otCap κ) κ,
        ProbOracleComp.runWith (realSubOracle C)
            (handlePartyInput (cap κ) (otCap κ) (comOTExtCap cap otCap κ) i x
              (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb)
            ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom,
              (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot) =
          let res := ideal.stepInput i x
          let real' := realOf C (cap κ) (otCap κ) κ sim res.2 track τ
          PMF.pure ((res.1, real'.hyb), (real'.hcom, real'.fot)) := fun τ => by
      cases x with
      | commit id b => exact runWith_partyInput_commit hInv hi id b τ
      | openLin ids => exact runWith_partyInput_openLin hInv hi ids τ
      | queryCommit id => exact runWith_partyInput_query hInv hi _ (Or.inl ⟨id, rfl⟩) τ
      | queryOpen ids => exact runWith_partyInput_query hInv hi _ (Or.inr (Or.inl ⟨ids, rfl⟩)) τ
      | proveAnd idA idB idD => exact runWith_partyInput_proveAnd hInv hi idA idB idD τ
      | queryAnd idA idB idD =>
        exact runWith_partyInput_query hInv hi _ (Or.inr (Or.inr ⟨idA, idB, idD, rfl⟩)) τ
      | comOTSend otId s0 s1 sOut => exact runWith_partyInput_comOTSend hInv hi otId s0 s1 sOut τ
      | comOTRecv otId sC sOut => exact runWith_partyInput_comOTRecv hInv hi otId sC sOut τ
      | queryOT sender otId => exact runWith_partyInput_queryOT hInv hi sender otId τ
    rw [← PMF.bind_pure_comp]; congr 1; funext τ
    dsimp only [Function.comp_apply]
    have h1 := closeEval_real_inl cap otCap κ C i x (realOf C (cap κ) (otCap κ) κ sim ideal track τ)
    erw [h1]; simp only [hi, ↓reduceIte, hpt τ, PMF.pure_map]

private theorem midKernel_step_inr_inl (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : ComOTInput) (sim : ComOTSimState) (ideal : ComOTState) (track : MidTrack) :
    (midKernel cap otCap κ C (.good sim ideal track)).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle (.inr (.inl (i, x)))).run s₁)) =
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle (.inr (.inl (i, x)))).run
          (.good sim ideal track))).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  rw [midKernel_bind_midHandle_inr]
  dsimp only [midKernel, comOTSim, StateT.run, updateTrack]
  rw [PMF.bind_map, ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp]
  congr 1; funext τ
  exact closeEval_real_inr_inl cap otCap κ C i x (realOf C (cap κ) (otCap κ) κ sim ideal track τ)

end Cslib.Crypto.Protocols.UC
