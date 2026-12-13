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
# Hop 1 (`comOTProtocol` ↔ `midMachine`): Receiver `recvFinish` Intertwining

Proves exact `0`-error single-step `midKernel` intertwining for `ComOTNetQ.recvFinish`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Helper definitions and algebraic lemmas for `recvFinish` -/

private theorem xor_finalCheck_bool (e0 e1 cV wV bOutVal z : Bool)
    (hW : (wV ^^ if cV then e1 else e0) = z) :
    (bOutVal ^^ wV ^^ if (e0 != e1) then cV else false) =
      if decide (bOutVal = z) then e0 else !e0 := by
  cases e0 <;> cases e1 <;> cases cV <;> cases wV <;> cases bOutVal <;> cases z <;> simp_all

private abbrev recvFinishZ (ideal : ComOTState) (sender : Fin 2)
    (slot0 slot1 slotC : ℕ) : Bool :=
  if ((ideal.hcomAnd.hcom.bank (1 - sender)).bits slotC).getD false then
    ((ideal.hcomAnd.hcom.bank sender).bits slot1).getD false
  else ((ideal.hcomAnd.hcom.bank sender).bits slot0).getD false

private abbrev recvFinishOk (ideal : ComOTState) (sender : Fin 2)
    (slot0 slot1 slotC slotOut : ℕ) : Bool :=
  match (ideal.hcomAnd.hcom.bank (1 - sender)).bits slotOut with
  | none => true
  | some b' => decide (b' = recvFinishZ ideal sender slot0 slot1 slotC)

private abbrev recvFinishIdeal (ideal : ComOTState) (sender : Fin 2)
    (otId slot0 slot1 slotC slotOut : ℕ) : ComOTState :=
  let z := recvFinishZ ideal sender slot0 slot1 slotC
  let rBank := ideal.hcomAnd.hcom.bank (1 - sender)
  let st1 : ComOTSlotState :=
    { ideal.otSlots sender otId with
      senderSub := some ⟨slot0, slot1, slotOut⟩
      recvDelivered := true
      outputBit := some z }
  let ideal1 := ideal.setOT sender otId st1
  match rBank.bits slotOut with
  | none =>
    let rb' := { rBank with bits := Function.update rBank.bits slotOut (some z) }
    { ideal1 with hcomAnd := { ideal1.hcomAnd with
        hcom := { bank := Function.update ideal1.hcomAnd.hcom.bank (1 - sender) rb' } } }
  | some _ => ideal1

private abbrev recvFinishSim (c κ : ℕ) (s1 : ComOTSimState) (ideal : ComOTState)
    (sender : Fin 2) (otId slot0 slot1 slotC slotOut : ℕ) (e0 e1 : Bool) : ComOTSimState :=
  let r := 1 - sender
  let ok := recvFinishOk ideal sender slot0 slot1 slotC slotOut
  let s1' := if ((s1.simHCom.hcom.bank r).bits slotOut).isNone then
      s1.commitSlot r slotOut false else s1
  let lf := finalCheckList c κ otId slotOut slotC e0 e1
  let s2' := s1'.openSlot r lf (if ok then e0 else !e0)
  s2'.setRecv sender otId (.done slot0 slot1 slotOut)

private theorem recvFinish_openLf {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} {otId slot0 slot1 : ℕ} {d : SimRecvData} {e0 e1 : Bool}
    (hRSub : (ideal.otSlots sender otId).recvSub = some ⟨d.slotC, d.slotOut⟩)
    (hCIs : ((ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotC).isSome = true)
    (τ : FullTape (otCap κ) κ)
    (hSound : (effWire C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) (majCircuit κ).outWire ^^
      if idealChoiceBit sender otId ideal then e1 else e0) =
      if idealChoiceBit sender otId ideal then
        ((ideal.hcomAnd.hcom.bank sender).bits slot1).getD false
      else ((ideal.hcomAnd.hcom.bank sender).bits slot0).getD false)
    (bCur : HComState) (bOutVal : Bool)
    (hBOut : bCur.bits d.slotOut = some bOutVal)
    (hBW : bCur.bits (majWireSlot (cap κ) κ otId (majCircuit κ).outWire) =
      some (effWire C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) (majCircuit κ).outWire))
    (hBC : bCur.bits d.slotC = (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotC) :
    let z := recvFinishZ ideal sender slot0 slot1 d.slotC
    let lf := finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1
    bCur.allCommitted lf = true ∧
      xorBits bCur.bits lf = (if decide (bOutVal = z) then e0 else !e0) := by
  intro z lf
  obtain ⟨cV, hcV⟩ := Option.isSome_iff_exists.mp hCIs
  refine ⟨?_, ?_⟩
  · unfold HComState.allCommitted lf finalCheckList
    simp only [List.all_cons, hBOut, hBW, Option.isSome_some, Bool.true_and]
    split_ifs <;> simp [hBC, hcV]
  · have hW : (effWire C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) (majCircuit κ).outWire ^^
        if cV then e1 else e0) = z := by
      simpa [idealChoiceBit, hRSub, hcV, z, recvFinishZ] using hSound
    have hBool := xor_finalCheck_bool e0 e1 cV
      (effWire C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) (majCircuit κ).outWire) bOutVal z hW
    unfold lf finalCheckList
    simp only [xorBits, List.foldl_cons, Bool.false_xor, hBOut, hBW, Option.getD_some]
    by_cases hne : (e0 != e1) = true
    · simp only [hne, ↓reduceIte] at hBool ⊢
      simpa only [List.foldl_cons, List.foldl_nil, hBC, hcV, Option.getD_some] using hBool
    · have hneF : (e0 != e1) = false := Bool.eq_false_iff.mpr hne
      simp only [hneF, Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at hBool
      simp only [hneF, Bool.false_eq_true, ↓reduceIte]
      simpa only [List.foldl_nil] using hBool

private structure RecvFinishPres (C : Finset (Fin 2)) (cap otCap : ℕ → ℕ) (κ : ℕ)
    (s1 sim' : ComOTSimState) (ideal ideal' : ComOTState) (track : MidTrack)
    (τ : FullTape (otCap κ) κ) (sender : Fin 2) (otId : ℕ)
    (d : SimRecvData) (z : Bool) : Prop where
  bitsOutPres : ∀ p id, (p ≠ 1 - sender ∨ id ≠ d.slotOut ∨
      ((ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut).isSome = true) →
    (ideal'.hcomAnd.hcom.bank p).bits id = (ideal.hcomAnd.hcom.bank p).bits id
  idBankOther : ∀ p ≠ 1 - sender, ideal'.hcomAnd.hcom.bank p = ideal.hcomAnd.hcom.bank p
  idAnd : ideal'.hcomAnd.andSlots = ideal.hcomAnd.andSlots
  sSubHon : ∀ s' ot', s' ∉ C →
    (ideal'.otSlots s' ot').senderSub = (ideal.otSlots s' ot').senderSub
  rSubAll : ∀ s' ot', (ideal'.otSlots s' ot').recvSub = (ideal.otSlots s' ot').recvSub
  effA_eq : ∀ s' ot' r' b', s' ∉ C →
    effA C (cap κ) κ s' ot' sim' ideal' (track s' ot') (getSlotTape τ s' ot') r' b' =
      effA C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot') r' b'
  fotEq : sim'.simFOT = s1.simFOT
  effU_eq : ∀ s' ot', (1 - s') ∉ C →
    effU s' ot' ideal' (track s' ot') (getSlotTape τ s' ot') =
      effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot')
  effB_eq : ∀ s' ot' r', (1 - s') ∉ C →
    effB C κ s' ot' ideal' (track s' ot') (getSlotTape τ s' ot') r' =
      effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r'
  effY_eq : ∀ s' ot' r', (1 - s') ∉ C →
    effY C (cap κ) κ s' ot' sim' ideal' (track s' ot') (getSlotTape τ s' ot') r' =
      effY C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot') r'
  effZ_eq : ∀ s' ot', (1 - s') ∉ C →
    effZ C (cap κ) κ s' ot' sim' ideal' (track s' ot') (getSlotTape τ s' ot') =
      effZ C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot')
  outBitNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId →
    (ideal'.otSlots s' ot').outputBit = (ideal.otSlots s' ot').outputBit
  outBitSelf : (ideal'.otSlots sender otId).outputBit = some z

private theorem recvFinish_eff_pres {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv1 : GoodInv C cap otCap κ s1 ideal track)
    {sender : Fin 2} (hr : (1 - sender) ∉ C) {otId slot0 slot1 : ℕ} (hot : otId < otCap κ)
    {d : SimRecvData} (hph : s1.simRecv sender otId = .stage6Finish d)
    (hAuth : sender ∉ C → s1.simSenderAnn sender otId = some ⟨slot0, slot1, d.slotOut⟩)
    (e0 e1 : Bool) (τ : FullTape (otCap κ) κ) :
    RecvFinishPres C cap otCap κ s1
      (recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1)
      ideal (recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut)
      track τ sender otId d (recvFinishZ ideal sender slot0 slot1 d.slotC) := by
  let r := 1 - sender
  let rBank := ideal.hcomAnd.hcom.bank r
  let z := recvFinishZ ideal sender slot0 slot1 d.slotC
  let ideal' := recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut
  let sim' := recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1
  have hR0 := hInv1.recvSlot sender hr otId hot
  have hRVal := hR0.idealSubValid _ (hR0.dataSub d (by simp [hph, SimRecvPhase.data?]))
  have hBitsOutPres : ∀ p id,
      (p ≠ 1 - sender ∨ id ≠ d.slotOut ∨ (rBank.bits d.slotOut).isSome = true) →
      (ideal'.hcomAnd.hcom.bank p).bits id = (ideal.hcomAnd.hcom.bank p).bits id := by
    intro p id hcond
    dsimp only [ideal', recvFinishIdeal]
    cases hOut : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
    | some b' => rfl
    | none =>
      dsimp only [ComOTState.setOT]
      rcases hcond with h1 | h2 | h3
      · update_simp
      · by_cases hpr : p = 1 - sender
        · subst hpr; simp only [Function.update_self]; update_simp
        · update_simp
      · simp [rBank, r, hOut] at h3
  have hIdBankOther : ∀ p ≠ 1 - sender, ideal'.hcomAnd.hcom.bank p = ideal.hcomAnd.hcom.bank p := by
    intro p hpr; dsimp only [ideal', recvFinishIdeal]
    cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
      simp [ComOTState.setOT, Function.update_of_ne hpr]
  have hIdAnd : ideal'.hcomAnd.andSlots = ideal.hcomAnd.andSlots := by
    dsimp only [ideal', recvFinishIdeal]
    cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;> rfl
  have hOT' : ideal'.otSlots =
      (ideal.setOT sender otId { ideal.otSlots sender otId with
        senderSub := some ⟨slot0, slot1, d.slotOut⟩
        recvDelivered := true
        outputBit := some z }).otSlots := by
    dsimp only [ideal', recvFinishIdeal]
    cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;> rfl
  have hSSubHon : ∀ s' ot', s' ∉ C →
      (ideal'.otSlots s' ot').senderSub = (ideal.otSlots s' ot').senderSub := by
    intro s' ot' hs'; rw [hOT']
    by_cases hEq : s' = sender ∧ ot' = otId
    · obtain ⟨hsEq, hotEq⟩ := hEq; subst s'; subst ot'
      have hA := (hInv1.senderSlot sender hs' otId hot).annMatch _ (hAuth hs')
      simp [ComOTState.setOT, hA.1]
    · exact congrArg ComOTSlotState.senderSub
        (setOT_ne ideal sender s' otId ot' _ (not_and_or.mp hEq))
  have hRSubAll : ∀ s' ot', (ideal'.otSlots s' ot').recvSub = (ideal.otSlots s' ot').recvSub := by
    intro s' ot'; rw [hOT']
    by_cases hEq : s' = sender ∧ ot' = otId
    · obtain ⟨hsEq, hotEq⟩ := hEq; subst s'; subst ot'; simp [ComOTState.setOT]
    · exact congrArg ComOTSlotState.recvSub
        (setOT_ne ideal sender s' otId ot' _ (not_and_or.mp hEq))
  have hChoiceEq : ∀ s' ot', (1 - s') ∉ C →
      idealChoiceBit s' ot' ideal' = idealChoiceBit s' ot' ideal := by
    intro s' ot' hr'
    unfold idealChoiceBit; rw [hRSubAll s' ot']
    cases hSub : (ideal.otSlots s' ot').recvSub with
    | none => rfl
    | some sub =>
      have hot' : ot' < otCap κ := by
        by_contra hge
        have hOT0 := (hInv1.outOfRangeIdle s' ot' (by omega)).2.2.2.2.1
        rw [hOT0] at hSub; cases hSub
      have hValid := (hInv1.recvSlot s' hr' ot' hot').idealSubValid sub hSub
      have hEqB : (ideal'.hcomAnd.hcom.bank (1 - s')).bits sub.slotC =
          (ideal.hcomAnd.hcom.bank (1 - s')).bits sub.slotC := by
        by_cases hpr : 1 - s' = r
        · rw [hpr]; refine hBitsOutPres r sub.slotC ?_
          by_cases hsc : sub.slotC = d.slotOut
          · exact Or.inr (Or.inr (by dsimp only [rBank]; rw [← hsc, ← hpr]; exact hValid.2.2))
          · exact Or.inr (Or.inl hsc)
        · exact hBitsOutPres (1 - s') sub.slotC (Or.inl hpr)
      dsimp only; rw [hEqB]
  have hTargetEq : ∀ s' ot' br, s' ∉ C →
      targetE s' ot' ideal' (track s' ot') br = targetE s' ot' ideal (track s' ot') br := by
    intro s' ot' br hs'
    unfold targetE; rw [hSSubHon s' ot' hs']
    cases hSub : (ideal.otSlots s' ot').senderSub with
    | none => rfl
    | some sub =>
      have hot' : ot' < otCap κ := by
        by_contra hge
        have hOT0 := (hInv1.outOfRangeIdle s' ot' (by omega)).2.2.2.2.1
        rw [hOT0] at hSub; cases hSub
      have hValid := (hInv1.senderSlot s' hs' ot' hot').idealSubValid sub hSub
      have hSlotEq : ∀ sl, ((ideal.hcomAnd.hcom.bank s').bits sl).isSome = true →
          (ideal'.hcomAnd.hcom.bank s').bits sl = (ideal.hcomAnd.hcom.bank s').bits sl := by
        intro sl hsl
        by_cases hpr : s' = r
        · rw [hpr]; refine hBitsOutPres r sl ?_
          by_cases hEq : sl = d.slotOut
          · exact Or.inr (Or.inr (by dsimp only [rBank]; rw [← hEq, ← hpr]; exact hsl))
          · exact Or.inr (Or.inl hEq)
        · exact hBitsOutPres s' sl (Or.inl hpr)
      dsimp only; rw [hSlotEq _ hValid.2.2.2.1, hSlotEq _ hValid.2.2.2.2]
  have hA_eq : ∀ s' ot' r' b', s' ∉ C →
      effA C (cap κ) κ s' ot' sim' ideal' (track s' ot') (getSlotTape τ s' ot') r' b' =
        effA C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot') r' b' := by
    intro s' ot' r' b' hs'
    have hBitsU : (sim'.simHCom.hcom.bank (1 - s')).bits (uSlot (cap κ) κ ot') =
        (s1.simHCom.hcom.bank (1 - s')).bits (uSlot (cap κ) κ ot') := by
      have hneU : uSlot (cap κ) κ ot' ≠ d.slotOut := by
        have hlt : d.slotOut < cap κ := hRVal.2.1; unfold uSlot otBase; omega
      dsimp only [sim', recvFinishSim]
      by_cases hqr : 1 - s' = 1 - sender
      · rw [hqr]
        by_cases hN : ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone = true <;>
          simp [hN, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
            ComOTSimState.setBank, Function.update_of_ne hneU]
      · by_cases hN : ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone = true <;>
          simp [hN, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
            ComOTSimState.setBank, Function.update_of_ne hqr]
    have hAB : sim'.simABits = s1.simABits := by
      dsimp only [sim', recvFinishSim]
      by_cases hN : ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone = true <;>
        simp [hN, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
          ComOTSimState.setBank]
    unfold effA block0Val blockOthers rawA
    simp only [hTargetEq s' ot' _ hs', hBitsU, hAB]
  have hFOT : sim'.simFOT = s1.simFOT := by
    dsimp only [sim', recvFinishSim]
    by_cases hN : ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone = true <;>
      simp [hN, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
        ComOTSimState.setBank]
  have hU_eq : ∀ s' ot', (1 - s') ∉ C →
      effU s' ot' ideal' (track s' ot') (getSlotTape τ s' ot') =
        effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' hr' => by
    unfold effU; rw [hChoiceEq s' ot' hr']
  have hB_eq : ∀ s' ot' r', (1 - s') ∉ C →
      effB C κ s' ot' ideal' (track s' ot') (getSlotTape τ s' ot') r' =
        effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r' := fun s' ot' r' hr' => by
    unfold effB; dsimp only; rw [hU_eq s' ot' hr']
  have hY_eq : ∀ s' ot' r', (1 - s') ∉ C →
      effY C (cap κ) κ s' ot' sim' ideal' (track s' ot') (getSlotTape τ s' ot') r' =
        effY C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot') r' :=
          fun s' ot' r' hr' => by
    unfold effY; dsimp only; rw [hB_eq s' ot' r' hr']
    by_cases hs' : s' ∈ C
    · simp [hs', hFOT]
    · simp [hs', hA_eq s' ot' r' _ hs']
  have hZ_eq : ∀ s' ot', (1 - s') ∉ C →
      effZ C (cap κ) κ s' ot' sim' ideal' (track s' ot') (getSlotTape τ s' ot') =
        effZ C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' hr' =>
    funext fun j' => by
      unfold effZ effBlockY; dsimp only; rw [hU_eq s' ot' hr']
      by_cases hj' : j' < majWidth κ
      · simp only [hj', ↓reduceIte]; rw [xorRange_congr fun k' _ => hY_eq s' ot' _ hr']
      · simp only [hj', ↓reduceIte]
  have hOutBitNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId →
      (ideal'.otSlots s' ot').outputBit = (ideal.otSlots s' ot').outputBit := fun s' ot' hne => by
    rw [hOT']; exact congrArg ComOTSlotState.outputBit (setOT_ne ideal sender s' otId ot' _ hne)
  have hOutBitSelf : (ideal'.otSlots sender otId).outputBit = some z := by
    rw [hOT']; simp [ComOTState.setOT]
  exact ⟨hBitsOutPres, hIdBankOther, hIdAnd, hSSubHon, hRSubAll, hA_eq, hFOT,
    hU_eq, hB_eq, hY_eq, hZ_eq, hOutBitNe, hOutBitSelf⟩

private theorem recvFinish_hyb_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv1 : GoodInv C cap otCap κ s1 ideal track)
    {sender : Fin 2} (hr : (1 - sender) ∉ C) {otId slot0 slot1 : ℕ} (hot : otId < otCap κ)
    {d : SimRecvData} (hph : s1.simRecv sender otId = .stage6Finish d)
    (hAuth : sender ∉ C → s1.simSenderAnn sender otId = some ⟨slot0, slot1, d.slotOut⟩)
    (e0 e1 : Bool) (τ : FullTape (otCap κ) κ) (hyb1 : ComOTHybridState)
    (hPB1 : hyb1.proverBits = (realOf C (cap κ) (otCap κ) κ
      (recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1)
      (recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut) track τ).hyb.proverBits)
    (hSA1 : hyb1.senderAnn = (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderAnn)
    (hRA1 : hyb1.recvAnn = (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvAnn)
    (hCR1 : hyb1.sentCoinR = (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.sentCoinR)
    (hSP1 : hyb1.senderPhase = (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderPhase)
    (hRP1 : hyb1.recvPhase = (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase) :
    hyb1.setRecv sender otId (.done slot0 slot1 d.slotOut
        (recvFinishZ ideal sender slot0 slot1 d.slotC)) =
      (realOf C (cap κ) (otCap κ) κ
        (recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1)
        (recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut) track τ).hyb := by
  let z := recvFinishZ ideal sender slot0 slot1 d.slotC
  let ideal' := recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut
  let sim' := recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1
  have hP := recvFinish_eff_pres hInv1 hr hot hph hAuth e0 e1 τ
  dsimp only [ComOTHybridState.setRecv, realOf]
  congr 1
  · rw [hSA1]; funext s' ot'; dsimp only [realOf]
    by_cases hs' : s' ∈ C
    · simp [hs']
    · simp [hs', hP.sSubHon s' ot' hs']
  · rw [hRA1]; funext s' ot'; dsimp only [realOf]; simp [hP.rSubAll s' ot']
  · rw [hCR1]; dsimp only [realOf, sim', recvFinishSim]
    by_cases hN : ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone = true <;>
      simp [hN, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
        ComOTSimState.setBank]
  · rw [hSP1]; funext s' ot'; dsimp only [realOf]; unfold realSenderPhase
    by_cases hs' : s' ∈ C
    · simp [hs']
    · simp only [hs', ↓reduceIte, hP.sSubHon s' ot' hs']
      have hSimS : sim'.simSender s' ot' = s1.simSender s' ot' := by
        dsimp only [sim', recvFinishSim]
        by_cases hN : ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone = true <;>
          simp [hN, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
            ComOTSimState.setBank]
      rw [hSimS]
      have hSD : ∀ d' rc cc,
          ((ideal.hcomAnd.hcom.bank s').bits d'.slot0).isSome = true →
          ((ideal.hcomAnd.hcom.bank s').bits d'.slot1).isSome = true →
          realSenderData C (cap κ) κ s' ot' s1 ideal (track s' ot')
            (getSlotTape τ s' ot') d' rc cc =
          realSenderData C (cap κ) κ s' ot' sim' ideal' (track s' ot')
            (getSlotTape τ s' ot') d' rc cc := fun d' rc cc hb0' hb1' => by
        have hSlotEq : ∀ sl, ((ideal.hcomAnd.hcom.bank s').bits sl).isSome = true →
            (ideal'.hcomAnd.hcom.bank s').bits sl = (ideal.hcomAnd.hcom.bank s').bits sl := by
          intro sl hsl
          by_cases hpr : s' = 1 - sender
          · rw [hpr]; refine hP.bitsOutPres (1 - sender) sl ?_
            by_cases hEq : sl = d.slotOut
            · exact Or.inr (Or.inr (by rw [← hEq, ← hpr]; exact hsl))
            · exact Or.inr (Or.inl hEq)
          · exact hP.bitsOutPres s' sl (Or.inl hpr)
        unfold realSenderData; dsimp only
        rw [hSlotEq _ hb0', hSlotEq _ hb1']; congr 1
        · funext r'; split_ifs <;> [exact (hP.effA_eq s' ot' r' false hs').symm; rfl]
        · funext r'; split_ifs <;> [exact (hP.effA_eq s' ot' r' true hs').symm; rfl]
      have hValidData : ∀ d', (s1.simSender s' ot').data? = some d' →
          ((ideal.hcomAnd.hcom.bank s').bits d'.slot0).isSome = true ∧
          ((ideal.hcomAnd.hcom.bank s').bits d'.slot1).isSome = true := fun d' hd' => by
        have hot' : ot' < otCap κ := by
          by_contra hge
          have := (hInv1.outOfRangeIdle s' ot' (by omega)).1
          rw [this] at hd'; cases hd'
        have hS' := hInv1.senderSlot s' hs' ot' hot'
        have hV := hS'.idealSubValid _ (hS'.dataSub d' hd')
        exact ⟨hV.2.2.2.1, hV.2.2.2.2⟩
      cases hSPh : s1.simSender s' ot' with
      | idle =>
        cases hSub : (ideal.otSlots s' ot').senderSub with
        | none => rfl
        | some sub =>
          have hV := (hInv1.senderSlot s' hs' ot' (by
            by_contra hge
            have hOT0 := (hInv1.outOfRangeIdle s' ot' (by omega)).2.2.2.2.1
            rw [hOT0] at hSub; cases hSub)).idealSubValid sub hSub
          exact congrArg (fun x => SenderOTPhase.rotSend x 0)
            (hSD _ 0 0 hV.2.2.2.1 hV.2.2.2.2)
      | done _ _ | aborted => rfl
      | rotSend d' _ | waitRecvRot d' _ | coinCommit d' _ | waitCoinR d' _
      | coinOpen d' _ | auditVerify d' _ | waitDelta d' _ | openAlign d' _
      | verifyZ d' _ | verifyCirc d' _ | waitD d' | waitFinal d' _ _ _ =>
        have hV := hValidData d' (by simp [hSPh, SimSenderPhase.data?])
        simp only [hSD d' _ _ hV.1 hV.2]; rfl
  · rw [hRP1]; funext s' ot'; by_cases hEq : s' = sender ∧ ot' = otId
    · obtain ⟨hsEq, hotEq⟩ := hEq; subst s'; subst ot'
      simp [realRecvPhase, hr, recvFinishSim, ComOTSimState.setRecv, hP.outBitSelf]
    · have hne : s' ≠ sender ∨ ot' ≠ otId := not_and_or.mp hEq
      have hUpd : Function.update (fun s ot => realRecvPhase C (cap κ) κ s ot s1 ideal
            (track s ot) (getSlotTape τ s ot)) sender
          (Function.update (fun ot => realRecvPhase C (cap κ) κ sender ot s1 ideal
            (track sender ot) (getSlotTape τ sender ot)) otId
            (.done slot0 slot1 d.slotOut z)) s' ot' =
          realRecvPhase C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot') :=
        update₂_of_ne _ sender s' otId ot' _ hne
      dsimp only [realOf]; rw [hUpd]; unfold realRecvPhase
      by_cases hr' : (1 - s') ∈ C
      · simp [hr']
      · simp only [hr', ↓reduceIte, hP.rSubAll s' ot', hP.outBitNe s' ot' hne]
        have hSimR : sim'.simRecv s' ot' = s1.simRecv s' ot' := by
          dsimp only [sim', recvFinishSim]
          rw [setRecv_ne _ sender s' otId ot' _ hne]
          by_cases hN : ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone = true <;>
            simp [hN, ComOTSimState.openSlot, ComOTSimState.commitSlot, ComOTSimState.setBank]
        rw [hSimR]
        have hRD : ∀ d' bc yc hu wc,
            ((ideal.hcomAnd.hcom.bank (1 - s')).bits d'.slotC).isSome = true →
            realRecvData C (cap κ) κ s' ot' s1 ideal (track s' ot')
              (getSlotTape τ s' ot') d' bc yc hu wc =
            realRecvData C (cap κ) κ s' ot' sim' ideal' (track s' ot')
              (getSlotTape τ s' ot') d' bc yc hu wc := fun d' bc yc hu wc hbc => by
          have hBC' : (ideal'.hcomAnd.hcom.bank (1 - s')).bits d'.slotC =
              (ideal.hcomAnd.hcom.bank (1 - s')).bits d'.slotC := by
            by_cases hpr : 1 - s' = 1 - sender
            · rw [hpr]; refine hP.bitsOutPres (1 - sender) d'.slotC ?_
              by_cases hEq : d'.slotC = d.slotOut
              · exact Or.inr (Or.inr (by rw [← hEq, ← hpr]; exact hbc))
              · exact Or.inr (Or.inl hEq)
            · exact hP.bitsOutPres (1 - s') d'.slotC (Or.inl hpr)
          unfold realRecvData effWire; rw [hBC']; congr 1
          · funext r'; split_ifs <;> [exact (hP.effB_eq s' ot' r' hr').symm; rfl]
          · funext r'; split_ifs <;> [exact (hP.effY_eq s' ot' r' hr').symm; rfl]
          · split_ifs <;> [exact (hP.effU_eq s' ot' hr').symm; rfl]
          · funext w; split_ifs <;> [rw [hP.effZ_eq s' ot' hr']; rfl]
        have hValidR : ∀ d', (s1.simRecv s' ot').data? = some d' →
            ((ideal.hcomAnd.hcom.bank (1 - s')).bits d'.slotC).isSome = true := fun d' hd' => by
          have hot' : ot' < otCap κ := by
            by_contra hge
            have := (hInv1.outOfRangeIdle s' ot' (by omega)).2.1
            rw [this] at hd'; cases hd'
          have hR' := hInv1.recvSlot s' hr' ot' hot'
          exact (hR'.idealSubValid _ (hR'.dataSub d' hd')).2.2
        cases hRPh : s1.simRecv s' ot' with
        | idle =>
          cases hSub : (ideal.otSlots s' ot').recvSub with
          | none => rfl
          | some sub =>
            have hot' : ot' < otCap κ := by
              by_contra hge
              have hOT0 := (hInv1.outOfRangeIdle s' ot' (by omega)).2.2.2.2.1
              rw [hOT0] at hSub; cases hSub
            have hV := (hInv1.recvSlot s' hr' ot' hot').idealSubValid sub hSub
            exact congrArg (fun x => RecvOTPhase.rotChoose x 0)
              (hRD _ 0 0 false 0 hV.2.2)
        | done _ _ _ | aborted => rfl
        | rotChoose d' _ | rotRecv d' _ | waitCoinS d' _ | coinSend d' _
        | auditStep d' _ | stage1Init d' | stage1Delta d' _ | stage2Z d' _
        | stage2Circ d' _ | stage6OpenD d' | stage6Finish d' =>
          have hV := hValidR d' (by simp [hRPh, SimRecvPhase.data?])
          simp only [hRD d' _ _ _ _ hV]; rfl

private theorem recvFinish_hcom_fot_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv1 : GoodInv C cap otCap κ s1 ideal track)
    {sender : Fin 2} (hr : (1 - sender) ∉ C) {otId slot0 slot1 : ℕ} (hot : otId < otCap κ)
    {d : SimRecvData} (hph : s1.simRecv sender otId = .stage6Finish d)
    (hAuth : sender ∉ C → s1.simSenderAnn sender otId = some ⟨slot0, slot1, d.slotOut⟩)
    (e0 e1 : Bool) (τ : FullTape (otCap κ) κ) (bCur : HComState)
    (hBCap : bCur.cap =
      ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank (1 - sender)).cap)
    (hBBlt : ∀ id < cap κ, bCur.bits id =
      ((recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut).hcomAnd.hcom.bank
        (1 - sender)).bits id)
    (hBBge : ∀ id, ¬(id < cap κ) → bCur.bits id =
      ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank (1 - sender)).bits id)
    (hBCD : bCur.comDelivered =
      ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank (1 - sender)).comDelivered)
    (hBOp : bCur.opened =
      ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank (1 - sender)).opened)
    (hBOD : bCur.openDelivered =
      ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank (1 - sender)).openDelivered)
    (hBAb : bCur.aborted =
      ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank (1 - sender)).aborted)
    (hBXor : xorBits bCur.bits (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1) =
      if recvFinishOk ideal sender slot0 slot1 d.slotC d.slotOut then e0 else !e0) :
    let real := realOf C (cap κ) (otCap κ) κ s1 ideal track τ
    let lf := finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1
    let bFin : HComState :=
      { bCur with opened := Function.update bCur.opened lf (some (xorBits bCur.bits lf)) }
    let ideal' := recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut
    let sim' := recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1
    ({ hcom := { bank := Function.update real.hcom.hcom.bank (1 - sender) bFin }
       andSlots := real.hcom.andSlots } : HComAndState) =
      (realOf C (cap κ) (otCap κ) κ sim' ideal' track τ).hcom ∧
    real.fot = (realOf C (cap κ) (otCap κ) κ sim' ideal' track τ).fot := by
  intro real lf bFin ideal' sim'
  have hP : RecvFinishPres C cap otCap κ s1 sim' ideal ideal' track τ sender otId d
      (recvFinishZ ideal sender slot0 slot1 d.slotC) :=
    recvFinish_eff_pres hInv1 hr hot hph hAuth e0 e1 τ
  have hR0 := hInv1.recvSlot sender hr otId hot
  have hRVal := hR0.idealSubValid _ (hR0.dataSub d (by simp [hph, SimRecvPhase.data?]))
  have hOutSlotGe : ¬(majWireSlot (cap κ) κ otId (majCircuit κ).outWire < cap κ) := by
    unfold majWireSlot zSlot circWireSlot otBase; split_ifs <;> omega
  have hLfNU : lf.all (· < cap κ) = false := by
    simp [lf, finalCheckList, hOutSlotGe]
  constructor
  · rw [HComAndState.mk.injEq]
    refine ⟨?_, by
      funext p idD; dsimp only [real, realOf]
      have hAndS : sim'.simHCom.andSlots = s1.simHCom.andSlots := by
        dsimp only [sim', recvFinishSim]
        by_cases hN : ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone = true <;>
          simp [hN, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
            ComOTSimState.setBank]
      simp only [hP.idAnd, hAndS]⟩
    rw [HCom2State.mk.injEq]; funext p
    by_cases hpr : p = 1 - sender
    · subst hpr; rw [Function.update_self]
      have hSimR_meta :
          (sim'.simHCom.hcom.bank (1 - sender)).cap = (s1.simHCom.hcom.bank (1 - sender)).cap ∧
          (sim'.simHCom.hcom.bank (1 - sender)).comDelivered =
            (s1.simHCom.hcom.bank (1 - sender)).comDelivered ∧
          (sim'.simHCom.hcom.bank (1 - sender)).openDelivered =
            (s1.simHCom.hcom.bank (1 - sender)).openDelivered ∧
          (sim'.simHCom.hcom.bank (1 - sender)).aborted =
            (s1.simHCom.hcom.bank (1 - sender)).aborted ∧
          (∀ id, ¬(id < cap κ) →
            (sim'.simHCom.hcom.bank (1 - sender)).bits id =
              (s1.simHCom.hcom.bank (1 - sender)).bits id) ∧
          (sim'.simHCom.hcom.bank (1 - sender)).opened =
            Function.update (s1.simHCom.hcom.bank (1 - sender)).opened lf
              (some (if recvFinishOk ideal sender slot0 slot1 d.slotC d.slotOut then e0
                else !e0)) := by
        have hneOut : ∀ id, ¬(id < cap κ) → id ≠ d.slotOut := fun id hge h => hge (h ▸ hRVal.2.1)
        dsimp only [sim', recvFinishSim, lf]
        by_cases hN : ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone = true
        · simp only [hN, ↓reduceIte]
          refine ⟨by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
              ComOTSimState.setBank],
            by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
              ComOTSimState.setBank],
            by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
              ComOTSimState.setBank],
            by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
              ComOTSimState.setBank],
            fun id hge => by
              simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
                ComOTSimState.setBank, Function.update_of_ne (hneOut id hge)],
            by simp [ComOTSimState.setRecv, ComOTSimState.openSlot,
              ComOTSimState.commitSlot, ComOTSimState.setBank]⟩
        · simp only [hN]
          refine ⟨by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank],
            by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank],
            by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank],
            by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank],
            fun _ _ => by simp [ComOTSimState.setRecv, ComOTSimState.openSlot,
              ComOTSimState.setBank],
            by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank]⟩
      have hIdOpenEq : (ideal'.hcomAnd.hcom.bank (1 - sender)).opened =
          (ideal.hcomAnd.hcom.bank (1 - sender)).opened := by
        dsimp only [ideal', recvFinishIdeal]
        cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
          simp [ComOTState.setOT]
      have hEffScrR : ∀ id,
          effScratchBit C (cap κ) (otCap κ) κ sim' ideal' track τ (1 - sender) id =
          effScratchBit C (cap κ) (otCap κ) κ s1 ideal track τ (1 - sender) id := fun id => by
        unfold effScratchBit effScratchOff; dsimp only; split_ifs
        · exact hP.effA_eq (1 - sender) _ _ _ hr
        · rfl
        · exact hP.effB_eq (1 - (1 - sender)) _ _ (by rwa [fin2_sub_self])
        · exact hP.effY_eq (1 - (1 - sender)) _ _ (by rwa [fin2_sub_self])
        · exact hP.effU_eq (1 - (1 - sender)) _ (by rwa [fin2_sub_self])
        · exact congrFun (hP.effZ_eq (1 - (1 - sender)) _ (by rwa [fin2_sub_self])) _
        · unfold effWire; rw [hP.effZ_eq (1 - (1 - sender)) _ (by rwa [fin2_sub_self])]
      dsimp only [bFin, realOf]; unfold realBank
      simp only [hr, ↓reduceIte, hSimR_meta.1, hSimR_meta.2.1, hSimR_meta.2.2.1,
        hSimR_meta.2.2.2.1, hIdOpenEq, hSimR_meta.2.2.2.2.2, HComState.mk.injEq]
      refine ⟨by simpa [realOf, realBank, hr] using hBCap, funext fun id => ?_,
        by simpa [realOf, realBank, hr] using hBCD, funext fun l => ?_,
        by simpa [realOf, realBank, hr] using hBOD,
        by simpa [realOf, realBank, hr] using hBAb⟩
      · by_cases hid : id < cap κ
        · simp only [hid, ↓reduceIte]; exact hBBlt id hid
        · simp only [hid, ↓reduceIte, hSimR_meta.2.2.2.2.1 id hid, hEffScrR id]
          simpa [realOf, realBank, hr, hid] using hBBge id hid
      · rw [hBXor]
        by_cases hl : l.all (· < cap κ) = true
        · simp only [hl, ↓reduceIte]
          rw [Function.update_of_ne (fun h => by rw [h, hLfNU] at hl; cases hl)]
          have hO := congrFun hBOp l
          simpa only [realOf, realBank, hr, ↓reduceIte, hl] using hO
        · have hlF : l.all (· < cap κ) = false := Bool.eq_false_iff.mpr hl
          simp only [hlF, Bool.false_eq_true, ↓reduceIte]
          by_cases hEq : l = lf
          · subst hEq; update_simp
          · update_simp
            have hO := congrFun hBOp l
            simpa only [realOf, realBank, hr, ↓reduceIte, hlF, Bool.false_eq_true] using hO
    · rw [Function.update_of_ne hpr]; dsimp only [real, realOf]; unfold realBank
      have hSimP : sim'.simHCom.hcom.bank p = s1.simHCom.hcom.bank p := by
        dsimp only [sim', recvFinishSim]
        by_cases hN : ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone = true <;>
          simp [hN, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
            ComOTSimState.setBank, Function.update_of_ne hpr]
      by_cases hpC : p ∈ C
      · simp [hpC, hSimP]
      · simp only [hpC, ↓reduceIte, hSimP, hP.idBankOther p hpr, HComState.mk.injEq,
          true_and, and_true]
        funext id; by_cases hid : id < cap κ
        · simp [hid]
        · simp only [hid, ↓reduceIte]; congr 2
          unfold effScratchBit effScratchOff; dsimp only; split_ifs
          · exact (hP.effA_eq p _ _ _ hpC).symm
          · rfl
          · exact (hP.effB_eq (1 - p) _ _ (by rwa [fin2_sub_self])).symm
          · exact (hP.effY_eq (1 - p) _ _ (by rwa [fin2_sub_self])).symm
          · exact (hP.effU_eq (1 - p) _ (by rwa [fin2_sub_self])).symm
          · exact (congrFun (hP.effZ_eq (1 - p) _ (by rwa [fin2_sub_self])) _).symm
          · unfold effWire; rw [hP.effZ_eq (1 - p) _ (by rwa [fin2_sub_self])]
  · funext dir sid; dsimp only [real, realOf]; unfold realFotEntry
    cases hF : s1.simFOT dir sid with
    | none => simp [hP.fotEq, hF]
    | some st =>
      simp only [hP.fotEq, hF, Option.map_some, Option.some.injEq]
      by_cases hRng : (decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
          decide (sid.idx < privRep κ)) = true
      · simp only [hRng, ↓reduceIte]; congr 1
        · by_cases hd : dir ∈ C
          · simp [hd]
          · simp [hd, hP.effA_eq dir sid.otId _ _ hd]
        · by_cases hr' : (1 - dir) ∈ C
          · simp [hr']
          · simp [hr', hP.effB_eq dir sid.otId _ hr']
      · simp only [hRng, Bool.false_eq_true, ↓reduceIte]

/-! ### `recvFinish` intertwining (`midKernel_step_recvFinish`) -/

/-- Exact `0`-error single-step `midKernel` intertwining on outer `recvFinish` queries. -/
theorem midKernel_step_recvFinish (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId slot0 slot1 : ℕ) (s : (midMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s) :
    (midKernel cap otCap κ C s).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle
            (.inr (.inr (.outer (.recvFinish sender otId slot0 slot1))))).run s₁)) =
      (Machine.closeEval (((midMachine cap otCap κ C).handle
          (.inr (.inr (.outer (.recvFinish sender otId slot0 slot1))))).run s)).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  refine midKernel_outer_party_dispatch (.recvFinish sender otId slot0 slot1) (1 - sender)
    sender otId s hs
    (handleRecvFinish C (cap κ) κ sender otId slot0 slot1)
    (simHandleRecvFinish C (cap κ) (otCap κ) κ sender otId slot0 slot1)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    fun sim ideal track _ hr s1 hSyncRun hInv1 _ hAnnS _ => ?_
  simp only [simHandleRecvFinish, ProbOracleComp.runWith_bind, hSyncRun, PMF.pure_bind]
  have hTrRf : ∀ s', updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.recvFinish sender otId slot0 slot1))) sim s' track = track := fun _ => rfl
  simp_rw [hTrRf]
  let sBank := s1.simHCom.hcom.bank sender
  cases hph : s1.simRecv sender otId with
  | stage6Finish d =>
    have hot : otId < otCap κ := by
      by_contra hge
      have ho := (hInv1.outOfRangeIdle sender otId (by omega)).2.1
      rw [hph] at ho; cases ho
    have hR0 := hInv1.recvSlot sender hr otId hot
    have hRSub := hR0.dataSub d (by simp [hph, SimRecvPhase.data?])
    have hRVal := hR0.idealSubValid _ hRSub
    have hDTr : (track sender otId).rOpenedD = true := by simpa [hph] using hR0.rOpenedDEq
    have hDBitTr : (track sender otId).rDBit = d.dBit :=
      (hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])).2.2.2.2.2.2.2 hph
    have hAuthEq : (if sender ∈ C then true
          else s1.simSenderAnn sender otId == some ⟨slot0, slot1, d.slotOut⟩) =
        (if sender ∈ C then true
          else (if sender ∈ C then none else (ideal.otSlots sender otId).senderSub) ==
            some ⟨slot0, slot1, d.slotOut⟩) := by
      by_cases hsC : sender ∈ C
      · simp [hsC]
      · simp [hsC, hAnnS hsC hot]
    by_cases hCond : (decide (slot0 < cap κ) && decide (slot1 < cap κ) &&
        (if sender ∈ C then true
         else s1.simSenderAnn sender otId == some ⟨slot0, slot1, d.slotOut⟩)) = true
    · simp only [hCond, ↓reduceIte]
      have h0 : slot0 < cap κ := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond; exact hCond.1.1
      have h1 : slot1 < cap κ := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond; exact hCond.1.2
      have hAuth : sender ∉ C → s1.simSenderAnn sender otId = some ⟨slot0, slot1, d.slotOut⟩ := by
        intro hns; simp only [Bool.and_eq_true, hns, ↓reduceIte, beq_iff_eq] at hCond
        exact hCond.2
      let surv0 := survSide κ d.cSBits d.cRBits 0
      let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
      let le0 := eOpenList (cap κ) κ otId surv0 delta0 d.dBit slot0
      let le1 := eOpenList (cap κ) κ otId surv0 delta0 (!d.dBit) slot1
      have hENU : ∀ br sl,
          (eOpenList (cap κ) κ otId surv0 delta0 br sl).all (· < cap κ) = false := by
        intro br sl; rw [List.all_eq_false]
        refine ⟨aSlot (cap κ) κ otId 0 0 (surv0 0) (delta0 0 ^^ br), ?_, ?_⟩
        · simp only [eOpenList, List.mem_append, blockASlots, List.mem_map, List.mem_range]
          exact Or.inl ⟨0, privRep_pos κ, rfl⟩
        · cases delta0 0 ^^ br <;> unfold aSlot a0Slot a1Slot otBase <;> simp <;> omega
      have hQCom : ∀ sl τ,
          (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepInput (1 - sender)
            (.queryCommit sl) =
            (if sBank.comDelivered sl then some (.committed sl)
             else if sBank.aborted then some .aborted else none,
             (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom) := fun sl τ =>
        realHCom_queryCommit_eq sender sl τ
      have hQOp : ∀ br sl τ,
          (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepInput (1 - sender)
            (.queryOpen (eOpenList (cap κ) κ otId surv0 delta0 br sl)) =
            (if sBank.openDelivered (eOpenList (cap κ) κ otId surv0 delta0 br sl) then
               (sBank.opened (eOpenList (cap κ) κ otId surv0 delta0 br sl)).map
                 (HComAndOutput.openedLin (eOpenList (cap κ) κ otId surv0 delta0 br sl))
             else if sBank.aborted then some .aborted else none,
             (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom) := fun br sl τ =>
        realHCom_queryOpen_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
          (sim := s1) (ideal := ideal) (track := track) sender (hENU br sl) τ
      have hNoAbOp : ∀ l (o : Option Bool),
          (o.map (HComAndOutput.openedLin l) == some .aborted) = false := fun _ o =>
            by cases o <;> rfl
      have hDBitReal : ∀ τ : FullTape (otCap κ) κ,
          let rd := realRecvData C (cap κ) κ sender otId s1 ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
            (majWidth κ + (majCircuit κ).gates.length)
          (rd.uBit ^^ rd.cBit) = d.dBit := fun τ => by
        simp only [realRecvData, effU, hDTr, hDBitTr, idealChoiceBit, hRSub, ↓reduceIte]
        generalize ((ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotC).getD false = cB
        cases d.dBit <;> cases cB <;> rfl
      have hCondR : ∀ τ, (decide (slot0 < cap κ) && decide (slot1 < cap κ) &&
          (if sender ∈ C then true else
            (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderAnn sender otId ==
              some ⟨slot0, slot1, d.slotOut⟩)) = true := fun τ => by
        simpa [realOf, hAuthEq] using hCond
      have hAbEq : ((if sBank.comDelivered slot0 then some (HComAndOutput.committed slot0)
              else if sBank.aborted then some .aborted else none) == some .aborted ||
            (if sBank.comDelivered slot1 then some (HComAndOutput.committed slot1)
              else if sBank.aborted then some .aborted else none) == some .aborted ||
            (if sBank.openDelivered le0 then (sBank.opened le0).map (HComAndOutput.openedLin le0)
              else if sBank.aborted then some .aborted else none) == some .aborted ||
            (if sBank.openDelivered le1 then (sBank.opened le1).map (HComAndOutput.openedLin le1)
              else if sBank.aborted then some .aborted else none) == some .aborted) =
            ((!sBank.comDelivered slot0 && sBank.aborted) ||
              (!sBank.comDelivered slot1 && sBank.aborted) ||
              (!sBank.openDelivered le0 && sBank.aborted) ||
              (!sBank.openDelivered le1 && sBank.aborted)) := by
        cases sBank.comDelivered slot0 <;> cases sBank.comDelivered slot1 <;>
          cases sBank.openDelivered le0 <;> cases sBank.openDelivered le1 <;>
          cases sBank.aborted <;> simp [hNoAbOp]
      cases hAb : ((!sBank.comDelivered slot0 && sBank.aborted) ||
          (!sBank.comDelivered slot1 && sBank.aborted) ||
          (!sBank.openDelivered le0 && sBank.aborted) ||
          (!sBank.openDelivered le1 && sBank.aborted)) with
      | true =>
        have hAbR := hAbEq.trans hAb
        simp only [↓reduceIte, runWith_recv_abort sender otId, PMF.pure_bind,
          ← PMF.bind_pure_comp, Function.comp_def]
        refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
        let rd := realRecvData C (cap κ) κ sender otId s1 ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
          (majWidth κ + (majCircuit κ).gates.length)
        have hPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase sender otId =
            .stage6Finish rd := by
          simp [rd, realOf, realRecvPhase, hr, hph]
        have hDB : (rd.uBit ^^ rd.cBit) = d.dBit := hDBitReal τ
        have hQ0 := hQOp d.dBit slot0 τ
        have hQ1 := hQOp (!d.dBit) slot1 τ
        dsimp only [le0, le1, surv0, delta0] at hQ0 hQ1 hAbR
        have hcS : rd.cSBits = d.cSBits := rfl
        have hcR : rd.cRBits = d.cRBits := rfl
        have hdB : rd.deltaBits = d.deltaBits := rfl
        have hSO : rd.slotOut = d.slotOut := rfl
        simp only [handleRecvFinish, hPh, hSO, hCondR τ, hDB, hcS, hcR, hdB,
          ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, hQCom slot0 τ, hQCom slot1 τ,
          hQ0, hQ1, hAbR, ↓reduceIte, PMF.pure_bind, ProbOracleComp.runWith_pure,
          realOf_recv_abort hr otId τ]
      | false =>
        have hAbRF := hAbEq.trans hAb
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hDel : (sBank.comDelivered slot0 && sBank.comDelivered slot1 &&
            sBank.openDelivered le0 && sBank.openDelivered le1) = true
        · have hDelS := hDel
          dsimp only [sBank, le0, le1, surv0, delta0] at hDelS
          simp only [hDelS, ↓reduceIte]
          simp only [Bool.and_eq_true] at hDel
          rcases hDel with ⟨⟨⟨hD0, hD1⟩, hE0⟩, hE1⟩
          obtain ⟨e0,
            he0⟩ := Option.isSome_iff_exists.mp ((hInv1.bankRel sender).openDelOpened le0 hE0)
          obtain ⟨e1,
            he1⟩ := Option.isSome_iff_exists.mp ((hInv1.bankRel sender).openDelOpened le1 hE1)
          have he0S := he0; have he1S := he1
          dsimp only [sBank, le0, le1, surv0, delta0] at he0S he1S
          simp only [he0S, he1S]
          have hRC := runWith_recvFinish_commit hInv1 hr hot h0 h1 hph hAuth hD0 hD1
          let z := recvFinishZ ideal sender slot0 slot1 d.slotC
          let ok := recvFinishOk ideal sender slot0 slot1 d.slotC d.slotOut
          let ideal' := recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut
          let sim' :=
              recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1
          have hAssoc : ProbOracleComp.runWith (idealPureOracle C) (do
              let _ ← if sender ∈ C then
                  queryNet (.inl (sender, .comOTSend otId slot0 slot1 d.slotOut))
                else pure (.inl none)
              let _ ← queryNet (.inr (.deliverRecvOT sender otId))
              let rMatch ← queryNet (.inr (.commitOutOT sender otId))
              let ok' := match rMatch with | .inr (.outMatch (some b)) => b | _ => true
              let s1a := if ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone then
                  s1.commitSlot (1 - sender) d.slotOut false else s1
              let s2a := s1a.openSlot (1 - sender)
                (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1)
                (if ok' then e0 else !e0)
              return (ComOTNetR.ack,
                s2a.setRecv sender otId (.done slot0 slot1 d.slotOut))) ideal =
            (ProbOracleComp.runWith (idealPureOracle C) (do
              let _ ← if sender ∈ C then
                  queryNet (.inl (sender, .comOTSend otId slot0 slot1 d.slotOut))
                else pure (.inl none)
              let _ ← queryNet (.inr (.deliverRecvOT sender otId))
              let rMatch ← queryNet (.inr (.commitOutOT sender otId))
              pure (match rMatch with | .inr (.outMatch (some b)) => b | _ => true)) ideal).map
              fun (ok', id') =>
                let s1a := if ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone then
                    s1.commitSlot (1 - sender) d.slotOut false else s1
                let s2a := s1a.openSlot (1 - sender)
                  (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1)
                  (if ok' then e0 else !e0)
                ((ComOTNetR.ack, s2a.setRecv sender otId (.done slot0 slot1 d.slotOut)),
                  id') := by
            by_cases hsC : sender ∈ C <;>
              simp only [hsC, ↓reduceIte, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_bind, PMF.pure_map]
          erw [hAssoc, hRC, PMF.pure_map, PMF.pure_bind]
          dsimp only
          erw [← PMF.bind_pure_comp]
          refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
          let real := realOf C (cap κ) (otCap κ) κ s1 ideal track τ
          let rd := realRecvData C (cap κ) κ sender otId s1 ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
            (majWidth κ + (majCircuit κ).gates.length)
          have hPh : real.hyb.recvPhase sender otId = .stage6Finish rd := by
            simp [rd, real, realOf, realRecvPhase, hr, hph]
          have hSound := recv_finish_sound hInv1 hr hot h0 h1 hph he0 he1 τ
          have hOutLt : (majCircuit κ).outWire < majWidth κ + (majCircuit κ).gates.length :=
            (majCircuit_wf κ).2.2
          have hMaxG : (majCircuit κ).gates.length ≤ majCircuitMaxGates κ := majCircuit_gates_le κ
          have hZReal : (rd.wireVals (majCircuit κ).outWire ^^ if rd.cBit then e1 else e0) =
              z := by
            simpa [rd, realRecvData, hOutLt, idealChoiceBit, hRSub, z, recvFinishZ] using hSound
          have hOutSlotBit : (real.hcom.hcom.bank (1 - sender)).bits
              (majWireSlot (cap κ) κ otId (majCircuit κ).outWire) =
              some (effWire C (cap κ) κ sender otId s1 ideal (track sender otId)
                (getSlotTape τ sender otId) (majCircuit κ).outWire) :=
            realBank_majWireSlot hInv1 hr hot (by simp [hph]) (by simp [hph, recvWireLim, hOutLt])
              (by omega) τ
          have hOutSlotGe : ¬(majWireSlot (cap κ) κ otId (majCircuit κ).outWire < cap κ) := by
            unfold majWireSlot zSlot circWireSlot otBase; split_ifs <;> omega
          have hPB : real.hyb.proverBits (1 - sender) d.slotOut =
              (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut := by
            simp [real, realOf, hr, hRVal.2.1]
          have hRB_out : (real.hcom.hcom.bank (1 - sender)).bits d.slotOut =
              (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut := by
            simp [real, realOf, realBank, hr, hRVal.2.1]
          have hCapR : (real.hcom.hcom.bank (1 - sender)).cap =
              cap κ + otCap κ * comOTStride κ := by
            simp [real, realOf, realBank, hr, (hInv1.bankRel (1 - sender)).simCap]
          have hOutLtExt : d.slotOut < cap κ + otCap κ * comOTStride κ := by
            have hlt : d.slotOut < cap κ := hRVal.2.1; omega
          have hDB : (rd.uBit ^^ rd.cBit) = d.dBit := hDBitReal τ
          have hQC0 := hQCom slot0 τ
          have hQC1 := hQCom slot1 τ
          have hQ0 := realHCom_queryOpen_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
            (sim := s1) (ideal := ideal) (track := track) sender (hENU d.dBit slot0) τ
          have hQ1 := realHCom_queryOpen_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
            (sim := s1) (ideal := ideal) (track := track) sender (hENU (!d.dBit) slot1) τ
          have hAbRF' := hAbRF; have hD0' := hD0; have hD1' := hD1
          have hE0' := hE0; have hE1' := hE1; have he0' := he0; have he1' := he1
          dsimp only [sBank, le0, le1, surv0, delta0] at hQC0 hQC1 hQ0 hQ1 hAbRF'
          dsimp only [sBank, le0, le1, surv0, delta0] at hD0' hD1' hE0' hE1' he0' he1'
          have hcS : rd.cSBits = d.cSBits := rfl
          have hcR : rd.cRBits = d.cRBits := rfl
          have hdB : rd.deltaBits = d.deltaBits := rfl
          have hSO : rd.slotOut = d.slotOut := rfl
          have hSC : rd.slotC = d.slotC := rfl
          dsimp only [real] at hPh hPB
          simp only [handleRecvFinish, hPh, hSO, hSC, hCondR τ, hDB, hcS, hcR, hdB,
            ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, hQC0, hQC1,
            hQ0, hQ1, hAbRF', Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
          simp only [hD0', hD1', hE0', hE1', he0', he1', Option.map_some, ↓reduceIte, hZReal, hPB]
          cases hOut : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
          | none =>
            have hOK : recvFinishOk ideal sender slot0 slot1 d.slotC d.slotOut = true := by
              simp [recvFinishOk, hOut]
            let bCur : HComState := { real.hcom.hcom.bank (1 - sender) with
              bits := Function.update (real.hcom.hcom.bank (1 - sender)).bits d.slotOut (some z) }
            have hStep1 : HComAndState.stepInput (1 - sender) (.commit d.slotOut z)
                (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom =
                (none, { real.hcom with
                  hcom :=
                    { bank := Function.update real.hcom.hcom.bank (1 - sender) bCur } }) := by
              simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
                real, hCapR, hOutLtExt, hRB_out, hOut, bCur]
            have hCNeO : d.slotC ≠ d.slotOut := fun h => by
              rw [h] at hRVal; simp [hOut] at hRVal
            have hWNeO : majWireSlot (cap κ) κ otId (majCircuit κ).outWire ≠ d.slotOut := fun h =>
              hOutSlotGe (h ▸ hRVal.2.1)
            have hOL := recvFinish_openLf (e0 := e0) (e1 := e1) hRSub hRVal.2.2 τ hSound bCur z
              (by simp [bCur])
              (by simp [bCur, Function.update_of_ne hWNeO, hOutSlotBit])
              (by simp [bCur, Function.update_of_ne hCNeO, real, realOf, realBank, hr, hRVal.1])
            have hOL1 : bCur.allCommitted (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0
                e1) =
                true := hOL.1
            have hHyb := recvFinish_hyb_eq hInv1 hr hot hph hAuth e0 e1 τ
              (real.hyb.setBit (1 - sender) d.slotOut z)
              (by funext p id; dsimp only [ComOTHybridState.setBit, real, realOf]
                  by_cases hpr : p = 1 - sender
                  · subst hpr; simp only [Function.update_self, hr, ↓reduceIte]
                    by_cases hid : id = d.slotOut
                    · subst hid; simp [hRVal.2.1, recvFinishIdeal, hOut, ComOTState.setOT, z]
                    · rw [Function.update_of_ne hid]
                      by_cases hlt : id < cap κ
                      · simp [hlt, recvFinishIdeal, hOut, ComOTState.setOT,
                          Function.update_of_ne hid]
                      · simp [hlt]
                  · rw [Function.update_of_ne hpr]
                    by_cases hpC : p ∈ C
                    · simp [hpC]
                    · simp [hpC, recvFinishIdeal, hOut, ComOTState.setOT,
                        Function.update_of_ne hpr])
              rfl rfl rfl rfl rfl
            have hHF := recvFinish_hcom_fot_eq hInv1 hr hot hph hAuth e0 e1 τ bCur rfl
              (fun id hid => by
                dsimp only [bCur, recvFinishIdeal, ComOTState.setOT]; rw [hOut]
                by_cases hEq : id = d.slotOut
                · subst hEq; simp [z]
                · simp [Function.update_of_ne hEq, real, realOf, realBank, hr, hid])
              (fun id hge => by
                dsimp only [bCur]
                exact Function.update_of_ne (fun (h : id = d.slotOut) => hge (h ▸ hRVal.2.1)) _ _)
              rfl rfl rfl rfl (by simpa [hOK, z] using hOL.2)
            let bFin : HComState := { bCur with
              opened := Function.update bCur.opened
                (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1)
                (some (xorBits bCur.bits
                  (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1))) }
            have hFlat : (⟨(real.hyb.setBit (1 - sender) d.slotOut z).setRecv sender otId
                  (.done slot0 slot1 d.slotOut z),
                { hcom := { bank := Function.update real.hcom.hcom.bank (1 - sender) bFin },
                  andSlots := real.hcom.andSlots },
                real.fot⟩ : RealFlatState) =
                realOf C (cap κ) (otCap κ) κ sim' ideal' track τ := by
              cases hR : realOf C (cap κ) (otCap κ) κ sim' ideal' track τ with
              | mk hyb' hcom' fot' =>
                dsimp only at hHF
                rw [hR] at hHyb hHF
                rw [RealFlatState.mk.injEq]; exact ⟨hHyb, hHF.1, hHF.2⟩
            simp only [Option.isNone_none, ↓reduceIte, ProbOracleComp.runWith_bind,
              realSubOracle_qHCom hr, hStep1, PMF.pure_bind]
            simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
              Function.update_self, hOL1, ↓reduceIte, Function.update_idem, PMF.pure_bind,
              ProbOracleComp.runWith_pure, PMF.pure_map]
            congr 1; simp only [Prod.mk.injEq, true_and]; congr 1
            simpa only [sim', ideal', recvFinishSim, recvFinishIdeal, recvFinishOk, hOut,
              ↓reduceIte] using hFlat
          | some b' =>
            have hOK : recvFinishOk ideal sender slot0 slot1 d.slotC d.slotOut =
                decide (b' = recvFinishZ ideal sender slot0 slot1 d.slotC) := by
              simp [recvFinishOk, hOut]
            have hOL := recvFinish_openLf (e0 := e0) (e1 := e1) hRSub hRVal.2.2 τ hSound
              (real.hcom.hcom.bank (1 - sender)) b' (by rw [hRB_out, hOut])
              hOutSlotBit (by simp [real, realOf, realBank, hr, hRVal.1])
            have hOL1 : ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank
                (1 - sender)).allCommitted
                (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1) = true := hOL.1
            have hHyb := recvFinish_hyb_eq hInv1 hr hot hph hAuth e0 e1 τ real.hyb
              (by funext p id; simp [real, realOf, recvFinishIdeal, hOut, ComOTState.setOT])
              rfl rfl rfl rfl rfl
            have hHF := recvFinish_hcom_fot_eq hInv1 hr hot hph hAuth e0 e1 τ
              (real.hcom.hcom.bank (1 - sender)) rfl
              (fun id hid => by
                simp [real, realOf, realBank, hr, hid, recvFinishIdeal, hOut, ComOTState.setOT])
              (fun _ _ => rfl) rfl rfl rfl rfl (by simpa [hOK] using hOL.2)
            let bFin : HComState := { real.hcom.hcom.bank (1 - sender) with
              opened := Function.update (real.hcom.hcom.bank (1 - sender)).opened
                (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1)
                (some (xorBits (real.hcom.hcom.bank (1 - sender)).bits
                  (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1))) }
            have hFlat : (⟨real.hyb.setRecv sender otId (.done slot0 slot1 d.slotOut z),
                { hcom := { bank := Function.update real.hcom.hcom.bank (1 - sender) bFin },
                  andSlots := real.hcom.andSlots },
                real.fot⟩ : RealFlatState) =
                realOf C (cap κ) (otCap κ) κ sim' ideal' track τ := by
              cases hR : realOf C (cap κ) (otCap κ) κ sim' ideal' track τ with
              | mk hyb' hcom' fot' =>
                dsimp only at hHF
                rw [hR] at hHyb hHF
                rw [RealFlatState.mk.injEq]; exact ⟨hHyb, hHF.1, hHF.2⟩
            simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, HComAndState.stepInput,
              HCom2State.stepInput, HComState.stepSender, hOL1, ↓reduceIte, PMF.pure_bind,
              ProbOracleComp.runWith_pure, PMF.pure_map]
            congr 1; simp only [Prod.mk.injEq, true_and]; congr 1
            simpa only [sim', ideal', recvFinishSim, recvFinishIdeal, recvFinishOk, hOut,
              ↓reduceIte] using hFlat
        · have hDelF : (sBank.comDelivered slot0 && sBank.comDelivered slot1 &&
              sBank.openDelivered le0 && sBank.openDelivered le1) = false :=
            Bool.eq_false_iff.mpr hDel
          have hDelFS := hDelF
          dsimp only [sBank, le0, le1, surv0, delta0] at hDelFS
          simp only [hDelFS, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
          refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
          let rd := realRecvData C (cap κ) κ sender otId s1 ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
            (majWidth κ + (majCircuit κ).gates.length)
          have hPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase sender otId =
              .stage6Finish rd := by
            simp [rd, realOf, realRecvPhase, hr, hph]
          have hDB : (rd.uBit ^^ rd.cBit) = d.dBit := hDBitReal τ
          have hQ0 := hQOp d.dBit slot0 τ
          have hQ1 := hQOp (!d.dBit) slot1 τ
          dsimp only [le0, le1, surv0, delta0] at hQ0 hQ1 hAbRF hAb hDelF
          have hcS : rd.cSBits = d.cSBits := rfl
          have hcR : rd.cRBits = d.cRBits := rfl
          have hdB : rd.deltaBits = d.deltaBits := rfl
          have hSO : rd.slotOut = d.slotOut := rfl
          simp only [handleRecvFinish, hPh, hSO, hCondR τ, hDB, hcS, hcR, hdB,
            ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, hQCom slot0 τ, hQCom slot1 τ,
            hQ0, hQ1, hAbRF, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
          revert hAb hDelF
          cases h1' : sBank.comDelivered slot0 <;> cases h2' : sBank.comDelivered slot1 <;>
            cases h3' : sBank.openDelivered (eOpenList (cap κ) κ otId (survSide κ d.cSBits
              d.cRBits 0)
              (fun k => d.deltaBits (pairIdx κ 0 k)) d.dBit slot0) <;>
            cases h4' : sBank.openDelivered (eOpenList (cap κ) κ otId (survSide κ d.cSBits
              d.cRBits 0)
              (fun k => d.deltaBits (pairIdx κ 0 k)) (!d.dBit) slot1) <;>
            cases h5' : sBank.aborted <;>
            intro hAbF hDelF
          all_goals first
            | (exfalso; simp at hAbF; done)
            | (exfalso; simp at hDelF; done)
            | (simp only [Bool.false_eq_true, ↓reduceIte];
               cases sBank.opened (eOpenList (cap κ) κ otId (survSide κ d.cSBits d.cRBits 0)
                 (fun k => d.deltaBits (pairIdx κ 0 k)) d.dBit slot0) <;>
               cases sBank.opened (eOpenList (cap κ) κ otId (survSide κ d.cSBits d.cRBits 0)
                 (fun k => d.deltaBits (pairIdx κ 0 k)) (!d.dBit) slot1) <;>
               simp [ProbOracleComp.runWith_pure])
    · have hCondF : (decide (slot0 < cap κ) && decide (slot1 < cap κ) &&
          (if sender ∈ C then true
           else s1.simSenderAnn sender otId == some ⟨slot0, slot1, d.slotOut⟩)) = false :=
        Bool.eq_false_iff.mpr hCond
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
      refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
      let rd := realRecvData C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
        (majWidth κ + (majCircuit κ).gates.length)
      have hPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase sender otId =
          .stage6Finish rd := by
        simp [rd, realOf, realRecvPhase, hr, hph]
      have hSO : rd.slotOut = d.slotOut := rfl
      have hCondRF : (decide (slot0 < cap κ) && decide (slot1 < cap κ) &&
          (if sender ∈ C then true else
            (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderAnn sender otId ==
              some ⟨slot0, slot1, d.slotOut⟩)) = false := by
        simpa [realOf, hAuthEq] using hCondF
      simp only [handleRecvFinish, hPh, hSO, hCondRF, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_bind]
  | _ =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
    refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
    have hNotF : ∀ rd,
        (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase sender otId ≠
          .stage6Finish rd := fun rd h => by
      dsimp only [realOf, realRecvPhase] at h
      simp only [hr, ↓reduceIte, hph] at h
      first | cases h | (cases hSub : (ideal.otSlots sender otId).recvSub <;> rw [hSub] at h <;>
        cases h)
    simp only [handleRecvFinish]
    cases hRPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase sender otId with
    | stage6Finish rd => exact (hNotF rd hRPh).elim
    | _ => simp [ProbOracleComp.runWith_pure]

end Cslib.Crypto.Protocols.UC
