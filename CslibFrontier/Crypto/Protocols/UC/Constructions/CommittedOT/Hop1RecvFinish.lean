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
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): Receiver `recvFinish` Intertwining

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

private abbrev recvFinishHyb (ideal : ComOTState) (sender : Fin 2)
    (slot0 slot1 slotC slotOut : ℕ) (hyb : ComOTHybridState) : ComOTHybridState :=
  if ((ideal.hcomAnd.hcom.bank (1 - sender)).bits slotOut).isNone then
    hyb.setBit (1 - sender) slotOut (recvFinishZ ideal sender slot0 slot1 slotC)
  else hyb

private abbrev recvFinishBank (ideal : ComOTState) (sender : Fin 2)
    (slot0 slot1 slotC slotOut : ℕ) (b : HComState) : HComState :=
  if ((ideal.hcomAnd.hcom.bank (1 - sender)).bits slotOut).isNone then
    { b with
      bits := Function.update b.bits slotOut (some (recvFinishZ ideal sender slot0 slot1 slotC)) }
  else b

private theorem recvFinish_openLf {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv1 : GoodInv C cap otCap κ s1 ideal track)
    {sender : Fin 2} (hr : (1 - sender) ∉ C) {otId slot0 slot1 : ℕ} (hot : otId < otCap κ)
    {d : SimRecvData} (hph : s1.simRecv sender otId = .stage6Finish d) {e0 e1 : Bool}
    (τ : FullTape (otCap κ) κ)
    (hSound : (effWire C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) (majCircuit κ).outWire ^^
      if idealChoiceBit sender otId ideal then e1 else e0) =
      if idealChoiceBit sender otId ideal then
        ((ideal.hcomAnd.hcom.bank sender).bits slot1).getD false
      else ((ideal.hcomAnd.hcom.bank sender).bits slot0).getD false) :
    let bCur := recvFinishBank ideal sender slot0 slot1 d.slotC d.slotOut
      ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank (1 - sender))
    let lf := finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1
    bCur.allCommitted lf = true ∧
      xorBits bCur.bits lf =
        (if recvFinishOk ideal sender slot0 slot1 d.slotC d.slotOut then e0 else !e0) := by
  intro bCur lf
  have hR0 := hInv1.recvSlot sender hr otId hot
  have hRSub := hR0.dataSub d (by simp [hph, SimRecvPhase.data?])
  have hRVal := hR0.idealSubValid _ hRSub
  obtain ⟨cV, hcV⟩ := Option.isSome_iff_exists.mp hRVal.2.2
  have hOutLt : (majCircuit κ).outWire < majWidth κ + (majCircuit κ).gates.length :=
    (majCircuit_wf κ).2.2
  have hMaxG : (majCircuit κ).gates.length ≤ majCircuitMaxGates κ := majCircuit_gates_le κ
  have hOutSlotBit : ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank
      (1 - sender)).bits (majWireSlot (cap κ) κ otId (majCircuit κ).outWire) =
      some (effWire C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) (majCircuit κ).outWire) :=
    realBank_majWireSlot hInv1 hr hot (by simp [hph]) (by simp [hph, recvWireLim, hOutLt])
      (by omega) τ
  have hWNeO : majWireSlot (cap κ) κ otId (majCircuit κ).outWire ≠ d.slotOut := fun h => by
    have hGe : ¬(majWireSlot (cap κ) κ otId (majCircuit κ).outWire < cap κ) := by
      unfold majWireSlot zSlot circWireSlot otBase
      split_ifs <;> omega
    exact hGe (h ▸ hRVal.2.1)
  have hB : ∃ bOutVal,
      bCur.bits d.slotOut = some bOutVal ∧
      bCur.bits (majWireSlot (cap κ) κ otId (majCircuit κ).outWire) =
        some (effWire C (cap κ) κ sender otId s1 ideal (track sender otId)
          (getSlotTape τ sender otId) (majCircuit κ).outWire) ∧
      bCur.bits d.slotC = some cV ∧
      recvFinishOk ideal sender slot0 slot1 d.slotC d.slotOut =
        decide (bOutVal = recvFinishZ ideal sender slot0 slot1 d.slotC) := by
    dsimp only [bCur, recvFinishBank, recvFinishOk]
    cases hOut : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
    | none =>
      have hCNeO : d.slotC ≠ d.slotOut := fun h => by
        rw [h, hOut] at hcV
        cases hcV
      exact ⟨recvFinishZ ideal sender slot0 slot1 d.slotC, by simp,
        by simp [Function.update_of_ne hWNeO, hOutSlotBit],
        by simp [Function.update_of_ne hCNeO, realOf, realBank, hr, hRVal.1, hcV], by simp⟩
    | some b' =>
      exact ⟨b', by simp [realOf, realBank, hr, hRVal.2.1, hOut], by simpa using hOutSlotBit,
        by simp [realOf, realBank, hr, hRVal.1, hcV], rfl⟩
  obtain ⟨bOutVal, hBOut, hBW, hBC, hOK⟩ := hB
  refine ⟨?_, ?_⟩
  · unfold HComState.allCommitted lf finalCheckList
    simp only [List.all_cons, hBOut, hBW, Option.isSome_some, Bool.true_and]
    split_ifs <;> simp [hBC]
  · have hW : (effWire C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) (majCircuit κ).outWire ^^
        if cV then e1 else e0) = recvFinishZ ideal sender slot0 slot1 d.slotC := by
      simpa [idealChoiceBit, hRSub, hcV, recvFinishZ] using hSound
    have hBool := xor_finalCheck_bool e0 e1 cV
      (effWire C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) (majCircuit κ).outWire) bOutVal _ hW
    rw [hOK]
    unfold lf finalCheckList
    simp only [xorBits, List.foldl_cons, Bool.false_xor, hBOut, hBW, Option.getD_some]
    by_cases hne : (e0 != e1) = true
    · simp only [hne, ↓reduceIte] at hBool ⊢
      simpa only [List.foldl_cons, List.foldl_nil, hBC, Option.getD_some] using hBool
    · have hneF : (e0 != e1) = false := Bool.eq_false_iff.mpr hne
      simp only [hneF, Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at hBool
      simp only [hneF, Bool.false_eq_true, ↓reduceIte]
      simpa only [List.foldl_nil] using hBool

private structure RecvFinishSimFields (c κ : ℕ) (s1 : ComOTSimState) (ideal : ComOTState)
    (sender : Fin 2) (otId slot0 slot1 slotC slotOut : ℕ) (e0 e1 : Bool) : Prop where
  simABits :
    (recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut e0 e1).simABits = s1.simABits
  simFOT :
    (recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut e0 e1).simFOT = s1.simFOT
  simSentCoinR :
    (recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut e0 e1).simSentCoinR =
      s1.simSentCoinR
  simSender :
    (recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut e0 e1).simSender =
      s1.simSender
  andSlots :
    (recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut e0 e1).simHCom.andSlots =
      s1.simHCom.andSlots
  simRecvNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId →
    (recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut e0 e1).simRecv s' ot' =
      s1.simRecv s' ot'
  bankOther : ∀ p ≠ 1 - sender,
    (recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut e0 e1).simHCom.hcom.bank p =
      s1.simHCom.hcom.bank p
  cap : ((recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut e0 e1).simHCom.hcom.bank
      (1 - sender)).cap = (s1.simHCom.hcom.bank (1 - sender)).cap
  comDel : ((recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut
      e0 e1).simHCom.hcom.bank (1 - sender)).comDelivered =
    (s1.simHCom.hcom.bank (1 - sender)).comDelivered
  openDel : ((recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut
      e0 e1).simHCom.hcom.bank (1 - sender)).openDelivered =
    (s1.simHCom.hcom.bank (1 - sender)).openDelivered
  aborted : ((recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut
      e0 e1).simHCom.hcom.bank (1 - sender)).aborted =
    (s1.simHCom.hcom.bank (1 - sender)).aborted
  bitsGe : ∀ id, ¬(id < c) →
    ((recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut e0 e1).simHCom.hcom.bank
      (1 - sender)).bits id = (s1.simHCom.hcom.bank (1 - sender)).bits id
  opened : ((recvFinishSim c κ s1 ideal sender otId slot0 slot1 slotC slotOut
      e0 e1).simHCom.hcom.bank (1 - sender)).opened =
    Function.update (s1.simHCom.hcom.bank (1 - sender)).opened
      (finalCheckList c κ otId slotOut slotC e0 e1)
      (some (if recvFinishOk ideal sender slot0 slot1 slotC slotOut then e0 else !e0))

private theorem recvFinishSim_fields {c : ℕ} (κ : ℕ) {s1 : ComOTSimState} {ideal : ComOTState}
    {sender : Fin 2} {otId slot0 slot1 slotC slotOut : ℕ} {e0 e1 : Bool}
    (hOutLt : slotOut < c) :
    RecvFinishSimFields c κ s1 ideal sender otId slot0 slot1 slotC slotOut e0 e1 := by
  have hneOut : ∀ id, ¬(id < c) → id ≠ slotOut := fun id hge h => hge (h ▸ hOutLt)
  by_cases hN : ((s1.simHCom.hcom.bank (1 - sender)).bits slotOut).isNone = true
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [recvFinishSim]
  all_goals simp only [hN, Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | rfl
    | exact fun s' ot' hne => setRecv_ne _ sender s' otId ot' _ hne
    | exact fun (p : Fin 2) hpr => by simp [ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hpr]
    | exact fun (id : ℕ) hge => by simp [ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne (hneOut id hge)]
    | simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
        ComOTSimState.setBank]

private structure RecvFinishPres (C : Finset (Fin 2)) (cap otCap : ℕ → ℕ) (κ : ℕ)
    (s1 sim' : ComOTSimState) (ideal ideal' : ComOTState) (track : MidTrack)
    (τ : FullTape (otCap κ) κ) (sender : Fin 2) (otId : ℕ) (z : Bool) : Prop where
  bitsIsSomePres : ∀ p sl, ((ideal.hcomAnd.hcom.bank p).bits sl).isSome = true →
    (ideal'.hcomAnd.hcom.bank p).bits sl = (ideal.hcomAnd.hcom.bank p).bits sl
  idBankOther : ∀ p ≠ 1 - sender, ideal'.hcomAnd.hcom.bank p = ideal.hcomAnd.hcom.bank p
  idAnd : ideal'.hcomAnd.andSlots = ideal.hcomAnd.andSlots
  sSubHon : ∀ s' ot', s' ∉ C →
    (ideal'.otSlots s' ot').senderSub = (ideal.otSlots s' ot').senderSub
  rSubAll : ∀ s' ot', (ideal'.otSlots s' ot').recvSub = (ideal.otSlots s' ot').recvSub
  effA_eq : ∀ s' ot' r' b', s' ∉ C →
    effA C (cap κ) κ s' ot' sim' ideal' (track s' ot') (getSlotTape τ s' ot') r' b' =
      effA C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot') r' b'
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
      track τ sender otId (recvFinishZ ideal sender slot0 slot1 d.slotC) := by
  let z := recvFinishZ ideal sender slot0 slot1 d.slotC
  let ideal' := recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut
  let sim' := recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1
  have hR0 := hInv1.recvSlot sender hr otId hot
  have hRVal := hR0.idealSubValid _ (hR0.dataSub d (by simp [hph, SimRecvPhase.data?]))
  have hOutLt : d.slotOut < cap κ := hRVal.2.1
  have hSF := recvFinishSim_fields κ (s1 := s1) (ideal := ideal) (sender := sender) (otId := otId)
    (slot0 := slot0) (slot1 := slot1) (slotC := d.slotC) (e0 := e0) (e1 := e1) hOutLt
  have hBitsIsSome : ∀ p sl, ((ideal.hcomAnd.hcom.bank p).bits sl).isSome = true →
      (ideal'.hcomAnd.hcom.bank p).bits sl = (ideal.hcomAnd.hcom.bank p).bits sl := by
    intro p sl hsl
    dsimp only [ideal', recvFinishIdeal]
    cases hOut : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
    | some _ => rfl
    | none =>
      dsimp only [ComOTState.setOT]
      by_cases hpr : p = 1 - sender
      · subst hpr
        have hne : sl ≠ d.slotOut := fun h => by
          rw [h, hOut] at hsl
          cases hsl
        simp [Function.update_of_ne hne]
      · simp [Function.update_of_ne hpr]
  have hIdBankOther : ∀ p ≠ 1 - sender, ideal'.hcomAnd.hcom.bank p = ideal.hcomAnd.hcom.bank p := by
    intro p hpr
    dsimp only [ideal', recvFinishIdeal]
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
    intro s' ot' hs'
    rw [hOT']
    by_cases hEq : s' = sender ∧ ot' = otId
    · obtain ⟨rfl, rfl⟩ := hEq
      have hA := (hInv1.senderSlot s' hs' ot' hot).annMatch _ (hAuth hs')
      simp [ComOTState.setOT, hA.1]
    · exact congrArg ComOTSlotState.senderSub
        (setOT_ne ideal sender s' otId ot' _ (not_and_or.mp hEq))
  have hRSubAll : ∀ s' ot', (ideal'.otSlots s' ot').recvSub = (ideal.otSlots s' ot').recvSub := by
    intro s' ot'
    rw [hOT']
    by_cases hEq : s' = sender ∧ ot' = otId
    · obtain ⟨rfl, rfl⟩ := hEq
      simp [ComOTState.setOT]
    · exact congrArg ComOTSlotState.recvSub
        (setOT_ne ideal sender s' otId ot' _ (not_and_or.mp hEq))
  have hChoiceEq : ∀ s' ot', (1 - s') ∉ C →
      idealChoiceBit s' ot' ideal' = idealChoiceBit s' ot' ideal := by
    intro s' ot' hr'
    unfold idealChoiceBit
    rw [hRSubAll s' ot']
    cases hSub : (ideal.otSlots s' ot').recvSub with
    | none => rfl
    | some sub =>
      have hot' : ot' < otCap κ := by
        by_contra hge
        have hOT0 := (hInv1.outOfRangeIdle s' ot' (by omega)).2.2.2.2.1
        rw [hOT0] at hSub
        cases hSub
      have hValid := (hInv1.recvSlot s' hr' ot' hot').idealSubValid sub hSub
      dsimp only
      rw [hBitsIsSome (1 - s') sub.slotC hValid.2.2]
  have hTargetEq : ∀ s' ot' br, s' ∉ C →
      targetE s' ot' ideal' (track s' ot') br = targetE s' ot' ideal (track s' ot') br := by
    intro s' ot' br hs'
    unfold targetE
    rw [hSSubHon s' ot' hs']
    cases hSub : (ideal.otSlots s' ot').senderSub with
    | none => rfl
    | some sub =>
      have hot' : ot' < otCap κ := by
        by_contra hge
        have hOT0 := (hInv1.outOfRangeIdle s' ot' (by omega)).2.2.2.2.1
        rw [hOT0] at hSub
        cases hSub
      have hValid := (hInv1.senderSlot s' hs' ot' hot').idealSubValid sub hSub
      dsimp only
      rw [hBitsIsSome s' _ hValid.2.2.2.1, hBitsIsSome s' _ hValid.2.2.2.2]
  have hA_eq : ∀ s' ot' r' b', s' ∉ C →
      effA C (cap κ) κ s' ot' sim' ideal' (track s' ot') (getSlotTape τ s' ot') r' b' =
        effA C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot') r' b' := by
    intro s' ot' r' b' hs'
    have hBitsU : (sim'.simHCom.hcom.bank (1 - s')).bits (uSlot (cap κ) κ ot') =
        (s1.simHCom.hcom.bank (1 - s')).bits (uSlot (cap κ) κ ot') := by
      by_cases hqr : 1 - s' = 1 - sender
      · rw [hqr]
        exact hSF.bitsGe (uSlot (cap κ) κ ot') (by unfold uSlot otBase; omega)
      · rw [hSF.bankOther (1 - s') hqr]
    unfold effA block0Val blockOthers rawA
    simp only [hTargetEq s' ot' _ hs', hBitsU, sim', hSF.simABits]
  have hU_eq : ∀ s' ot', (1 - s') ∉ C →
      effU s' ot' ideal' (track s' ot') (getSlotTape τ s' ot') =
        effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' hr' => by
    unfold effU
    rw [hChoiceEq s' ot' hr']
  have hB_eq : ∀ s' ot' r', (1 - s') ∉ C →
      effB C κ s' ot' ideal' (track s' ot') (getSlotTape τ s' ot') r' =
        effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r' := fun s' ot' r' hr' => by
    unfold effB
    dsimp only
    rw [hU_eq s' ot' hr']
  have hY_eq : ∀ s' ot' r', (1 - s') ∉ C →
      effY C (cap κ) κ s' ot' sim' ideal' (track s' ot') (getSlotTape τ s' ot') r' =
        effY C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot') r' :=
      fun s' ot' r' hr' => by
    unfold effY
    dsimp only
    rw [hB_eq s' ot' r' hr']
    by_cases hs' : s' ∈ C
    · simp [hs', sim', hSF.simFOT]
    · simp [hs', hA_eq s' ot' r' _ hs']
  have hZ_eq : ∀ s' ot', (1 - s') ∉ C →
      effZ C (cap κ) κ s' ot' sim' ideal' (track s' ot') (getSlotTape τ s' ot') =
        effZ C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot') :=
      fun s' ot' hr' => funext fun j' => by
    unfold effZ effBlockY
    dsimp only
    rw [hU_eq s' ot' hr']
    by_cases hj' : j' < majWidth κ
    · simp only [hj', ↓reduceIte]
      rw [xorRange_congr fun k' _ => hY_eq s' ot' _ hr']
    · simp only [hj', ↓reduceIte]
  have hOutBitNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId →
      (ideal'.otSlots s' ot').outputBit = (ideal.otSlots s' ot').outputBit := fun s' ot' hne => by
    rw [hOT']
    exact congrArg ComOTSlotState.outputBit (setOT_ne ideal sender s' otId ot' _ hne)
  have hOutBitSelf : (ideal'.otSlots sender otId).outputBit = some z := by
    rw [hOT']
    simp [ComOTState.setOT]
  exact ⟨hBitsIsSome, hIdBankOther, hIdAnd, hSSubHon, hRSubAll, hA_eq,
    hU_eq, hB_eq, hY_eq, hZ_eq, hOutBitNe, hOutBitSelf⟩

private theorem recvFinish_hyb_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv1 : GoodInv C cap otCap κ s1 ideal track)
    {sender : Fin 2} (hr : (1 - sender) ∉ C) {otId slot0 slot1 : ℕ} (hot : otId < otCap κ)
    {d : SimRecvData} (hph : s1.simRecv sender otId = .stage6Finish d)
    (hAuth : sender ∉ C → s1.simSenderAnn sender otId = some ⟨slot0, slot1, d.slotOut⟩)
    (e0 e1 : Bool) (τ : FullTape (otCap κ) κ) :
    (recvFinishHyb ideal sender slot0 slot1 d.slotC d.slotOut
        (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb).setRecv sender otId
        (.done slot0 slot1 d.slotOut (recvFinishZ ideal sender slot0 slot1 d.slotC)) =
      (realOf C (cap κ) (otCap κ) κ
        (recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1)
        (recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut) track τ).hyb := by
  let z := recvFinishZ ideal sender slot0 slot1 d.slotC
  let ideal' := recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut
  let sim' := recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1
  let hyb1 := recvFinishHyb ideal sender slot0 slot1 d.slotC d.slotOut
    (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb
  have hR0 := hInv1.recvSlot sender hr otId hot
  have hRVal := hR0.idealSubValid _ (hR0.dataSub d (by simp [hph, SimRecvPhase.data?]))
  have hOutLt : d.slotOut < cap κ := hRVal.2.1
  have hSF := recvFinishSim_fields κ (s1 := s1) (ideal := ideal) (sender := sender) (otId := otId)
    (slot0 := slot0) (slot1 := slot1) (slotC := d.slotC) (e0 := e0) (e1 := e1) hOutLt
  have hP := recvFinish_eff_pres hInv1 hr hot hph hAuth e0 e1 τ
  have hFields : hyb1.senderAnn = (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderAnn ∧
      hyb1.recvAnn = (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvAnn ∧
      hyb1.sentCoinR = (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.sentCoinR ∧
      hyb1.senderPhase = (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderPhase ∧
      hyb1.recvPhase = (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase := by
    dsimp only [hyb1, recvFinishHyb]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  change hyb1.setRecv sender otId (.done slot0 slot1 d.slotOut z) =
    (realOf C (cap κ) (otCap κ) κ sim' ideal' track τ).hyb
  dsimp only [ComOTHybridState.setRecv, realOf]
  congr 1
  · funext p id
    dsimp only [hyb1, recvFinishHyb, ideal', recvFinishIdeal, realOf]
    cases hOut : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
    | some _ => simp [ComOTState.setOT]
    | none =>
      simp only [Option.isNone_none, ↓reduceIte, ComOTHybridState.setBit, ComOTState.setOT]
      by_cases hpr : p = 1 - sender
      · subst hpr
        simp only [Function.update_self, hr, ↓reduceIte]
        by_cases hid : id = d.slotOut
        · subst hid
          simp [hOutLt]
        · update_simp
      · rw [Function.update_of_ne hpr]
        by_cases hpC : p ∈ C
        · simp [hpC]
        · simp only [hpC, ↓reduceIte]
          by_cases hlt : id < cap κ
          · simp only [hlt, ↓reduceIte]
            update_simp
          · simp [hlt]
  · rw [hFields.1]
    funext s' ot'
    dsimp only [realOf, ideal']
    by_cases hs' : s' ∈ C
    · simp [hs']
    · simp [hs', hP.sSubHon s' ot' hs']
  · rw [hFields.2.1]
    funext s' ot'
    dsimp only [realOf, ideal']
    simp [hP.rSubAll s' ot']
  · rw [hFields.2.2.1]
    exact hSF.simSentCoinR.symm
  · rw [hFields.2.2.2.1]
    funext s' ot'
    dsimp only [realOf, sim', ideal']
    unfold realSenderPhase
    by_cases hs' : s' ∈ C
    · simp [hs']
    · simp only [hs', ↓reduceIte, hP.sSubHon s' ot' hs', hSF.simSender]
      have hSD : ∀ d' rc cc,
          ((ideal.hcomAnd.hcom.bank s').bits d'.slot0).isSome = true →
          ((ideal.hcomAnd.hcom.bank s').bits d'.slot1).isSome = true →
          realSenderData C (cap κ) κ s' ot' s1 ideal (track s' ot')
            (getSlotTape τ s' ot') d' rc cc =
          realSenderData C (cap κ) κ s' ot'
            (recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1)
            (recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut) (track s' ot')
            (getSlotTape τ s' ot') d' rc cc := fun d' rc cc hb0' hb1' => by
        unfold realSenderData
        dsimp only
        rw [hP.bitsIsSomePres s' _ hb0', hP.bitsIsSomePres s' _ hb1']
        congr 1
        · funext r'
          split_ifs <;> [exact (hP.effA_eq s' ot' r' false hs').symm; rfl]
        · funext r'
          split_ifs <;> [exact (hP.effA_eq s' ot' r' true hs').symm; rfl]
      have hValidData : ∀ d', (s1.simSender s' ot').data? = some d' →
          ((ideal.hcomAnd.hcom.bank s').bits d'.slot0).isSome = true ∧
          ((ideal.hcomAnd.hcom.bank s').bits d'.slot1).isSome = true := fun d' hd' => by
        have hot' : ot' < otCap κ := by
          by_contra hge
          have hI := (hInv1.outOfRangeIdle s' ot' (by omega)).1
          rw [hI] at hd'
          cases hd'
        have hS' := hInv1.senderSlot s' hs' ot' hot'
        have hV := hS'.idealSubValid _ (hS'.dataSub d' hd')
        exact ⟨hV.2.2.2.1, hV.2.2.2.2⟩
      cases hSPh : s1.simSender s' ot' with
      | idle =>
        cases hSub : (ideal.otSlots s' ot').senderSub with
        | none => rfl
        | some sub =>
          have hot' : ot' < otCap κ := by
            by_contra hge
            have hOT0 := (hInv1.outOfRangeIdle s' ot' (by omega)).2.2.2.2.1
            rw [hOT0] at hSub
            cases hSub
          have hV := (hInv1.senderSlot s' hs' ot' hot').idealSubValid sub hSub
          exact congrArg (fun x => SenderOTPhase.rotSend x 0) (hSD _ 0 0 hV.2.2.2.1 hV.2.2.2.2)
      | done _ _ | aborted => rfl
      | rotSend d' _ | waitRecvRot d' _ | coinCommit d' _ | waitCoinR d' _
      | coinOpen d' _ | auditVerify d' _ | waitDelta d' _ | openAlign d' _
      | verifyZ d' _ | verifyCirc d' _ | waitD d' | waitFinal d' _ _ _ =>
        have hV := hValidData d' (by simp [hSPh, SimSenderPhase.data?])
        simp only [hSD d' _ _ hV.1 hV.2]
  · rw [hFields.2.2.2.2]
    funext s' ot'
    by_cases hEq : s' = sender ∧ ot' = otId
    · obtain ⟨rfl, rfl⟩ := hEq
      simp [realOf, realRecvPhase, hr, sim', ideal', z, recvFinishSim, ComOTSimState.setRecv,
        hP.outBitSelf]
    · have hne : s' ≠ sender ∨ ot' ≠ otId := not_and_or.mp hEq
      have hUpd : Function.update (fun s ot => realRecvPhase C (cap κ) κ s ot s1 ideal
            (track s ot) (getSlotTape τ s ot)) sender
          (Function.update (fun ot => realRecvPhase C (cap κ) κ sender ot s1 ideal
            (track sender ot) (getSlotTape τ sender ot)) otId
            (.done slot0 slot1 d.slotOut z)) s' ot' =
          realRecvPhase C (cap κ) κ s' ot' s1 ideal (track s' ot') (getSlotTape τ s' ot') :=
        update₂_of_ne _ sender s' otId ot' _ hne
      dsimp only [realOf, sim', ideal']
      rw [hUpd]
      unfold realRecvPhase
      by_cases hr' : (1 - s') ∈ C
      · simp [hr']
      · simp only [hr', ↓reduceIte, hP.rSubAll s' ot', hP.outBitNe s' ot' hne,
          hSF.simRecvNe s' ot' hne]
        have hRD : ∀ d' bc yc hu wc,
            ((ideal.hcomAnd.hcom.bank (1 - s')).bits d'.slotC).isSome = true →
            realRecvData C (cap κ) κ s' ot' s1 ideal (track s' ot')
              (getSlotTape τ s' ot') d' bc yc hu wc =
            realRecvData C (cap κ) κ s' ot'
              (recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1)
              (recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut) (track s' ot')
              (getSlotTape τ s' ot') d' bc yc hu wc := fun d' bc yc hu wc hbc => by
          unfold realRecvData effWire
          rw [hP.bitsIsSomePres (1 - s') _ hbc]
          congr 1
          · funext r'
            split_ifs <;> [exact (hP.effB_eq s' ot' r' hr').symm; rfl]
          · funext r'
            split_ifs <;> [exact (hP.effY_eq s' ot' r' hr').symm; rfl]
          · split_ifs <;> [exact (hP.effU_eq s' ot' hr').symm; rfl]
          · funext w
            split_ifs <;> [rw [hP.effZ_eq s' ot' hr']; rfl]
        have hValidR : ∀ d', (s1.simRecv s' ot').data? = some d' →
            ((ideal.hcomAnd.hcom.bank (1 - s')).bits d'.slotC).isSome = true := fun d' hd' => by
          have hot' : ot' < otCap κ := by
            by_contra hge
            have hI := (hInv1.outOfRangeIdle s' ot' (by omega)).2.1
            rw [hI] at hd'
            cases hd'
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
              rw [hOT0] at hSub
              cases hSub
            have hV := (hInv1.recvSlot s' hr' ot' hot').idealSubValid sub hSub
            exact congrArg (fun x => RecvOTPhase.rotChoose x 0) (hRD _ 0 0 false 0 hV.2.2)
        | done _ _ _ | aborted => rfl
        | rotChoose d' _ | rotRecv d' _ | waitCoinS d' _ | coinSend d' _
        | auditStep d' _ | stage1Init d' | stage1Delta d' _ | stage2Z d' _
        | stage2Circ d' _ | stage6OpenD d' | stage6Finish d' =>
          have hV := hValidR d' (by simp [hRPh, SimRecvPhase.data?])
          simp only [hRD d' _ _ _ _ hV]

private theorem recvFinish_flat_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv1 : GoodInv C cap otCap κ s1 ideal track)
    {sender : Fin 2} (hr : (1 - sender) ∉ C) {otId slot0 slot1 : ℕ} (hot : otId < otCap κ)
    {d : SimRecvData} (hph : s1.simRecv sender otId = .stage6Finish d)
    (hAuth : sender ∉ C → s1.simSenderAnn sender otId = some ⟨slot0, slot1, d.slotOut⟩)
    (e0 e1 : Bool) (τ : FullTape (otCap κ) κ)
    (hBXor : xorBits (recvFinishBank ideal sender slot0 slot1 d.slotC d.slotOut
        ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank (1 - sender))).bits
        (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1) =
      if recvFinishOk ideal sender slot0 slot1 d.slotC d.slotOut then e0 else !e0) :
    let real := realOf C (cap κ) (otCap κ) κ s1 ideal track τ
    let bCur := recvFinishBank ideal sender slot0 slot1 d.slotC d.slotOut
      (real.hcom.hcom.bank (1 - sender))
    let lf := finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1
    let bFin : HComState :=
      { bCur with opened := Function.update bCur.opened lf (some (xorBits bCur.bits lf)) }
    let ideal' := recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut
    let sim' := recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1
    (⟨(recvFinishHyb ideal sender slot0 slot1 d.slotC d.slotOut real.hyb).setRecv sender otId
        (.done slot0 slot1 d.slotOut (recvFinishZ ideal sender slot0 slot1 d.slotC)),
      ⟨⟨Function.update real.hcom.hcom.bank (1 - sender) bFin⟩, real.hcom.andSlots⟩,
      real.fot⟩ : RealFlatState) =
      realOf C (cap κ) (otCap κ) κ sim' ideal' track τ := by
  intro real bCur lf bFin ideal' sim'
  have hHyb := recvFinish_hyb_eq hInv1 hr hot hph hAuth e0 e1 τ
  have hP := recvFinish_eff_pres hInv1 hr hot hph hAuth e0 e1 τ
  have hR0 := hInv1.recvSlot sender hr otId hot
  have hRVal := hR0.idealSubValid _ (hR0.dataSub d (by simp [hph, SimRecvPhase.data?]))
  have hOutLt : d.slotOut < cap κ := hRVal.2.1
  have hSF := recvFinishSim_fields κ (s1 := s1) (ideal := ideal) (sender := sender) (otId := otId)
    (slot0 := slot0) (slot1 := slot1) (slotC := d.slotC) (e0 := e0) (e1 := e1) hOutLt
  have hOutSlotGe : ¬(majWireSlot (cap κ) κ otId (majCircuit κ).outWire < cap κ) := by
    unfold majWireSlot zSlot circWireSlot otBase
    split_ifs <;> omega
  have hLfNU : lf.all (· < cap κ) = false := by
    simp [lf, finalCheckList, hOutSlotGe]
  have hBMeta : bCur.cap = (real.hcom.hcom.bank (1 - sender)).cap ∧
      bCur.comDelivered = (real.hcom.hcom.bank (1 - sender)).comDelivered ∧
      bCur.opened = (real.hcom.hcom.bank (1 - sender)).opened ∧
      bCur.openDelivered = (real.hcom.hcom.bank (1 - sender)).openDelivered ∧
      bCur.aborted = (real.hcom.hcom.bank (1 - sender)).aborted := by
    dsimp only [bCur, recvFinishBank]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hEffScr : ∀ p ∉ C, ∀ id,
      effScratchBit C (cap κ) (otCap κ) κ
        (recvFinishSim (cap κ) κ s1 ideal sender otId slot0 slot1 d.slotC d.slotOut e0 e1)
        (recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut) track τ p id =
        effScratchBit C (cap κ) (otCap κ) κ s1 ideal track τ p id := fun p hpC id => by
    unfold effScratchBit effScratchOff
    dsimp only
    split_ifs
    · exact hP.effA_eq p _ _ _ hpC
    · rfl
    · exact hP.effB_eq (1 - p) _ _ (by rwa [fin2_sub_self])
    · exact hP.effY_eq (1 - p) _ _ (by rwa [fin2_sub_self])
    · exact hP.effU_eq (1 - p) _ (by rwa [fin2_sub_self])
    · exact congrFun (hP.effZ_eq (1 - p) _ (by rwa [fin2_sub_self])) _
    · unfold effWire
      rw [hP.effZ_eq (1 - p) _ (by rwa [fin2_sub_self])]
  have hHCom : (⟨⟨Function.update real.hcom.hcom.bank (1 - sender) bFin⟩,
      real.hcom.andSlots⟩ : HComAndState) =
      (realOf C (cap κ) (otCap κ) κ sim' ideal' track τ).hcom := by
    rw [HComAndState.mk.injEq]
    refine ⟨?_, funext fun p => funext fun idD => by
      dsimp only [real, realOf, sim', ideal']
      simp only [hP.idAnd, hSF.andSlots]⟩
    rw [HCom2State.mk.injEq]
    funext p
    by_cases hpr : p = 1 - sender
    · subst hpr
      rw [Function.update_self]
      have hIdOpenEq : (ideal'.hcomAnd.hcom.bank (1 - sender)).opened =
          (ideal.hcomAnd.hcom.bank (1 - sender)).opened := by
        dsimp only [ideal', recvFinishIdeal]
        cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
          simp [ComOTState.setOT]
      dsimp only [bFin, realOf]
      unfold realBank
      simp only [hr, ↓reduceIte, sim', hSF.cap, hSF.comDel, hSF.openDel, hSF.aborted,
        hIdOpenEq, hSF.opened, HComState.mk.injEq]
      refine ⟨by simpa [real, realOf, realBank, hr] using hBMeta.1, funext fun id => ?_,
        by simpa [real, realOf, realBank, hr] using hBMeta.2.1, ?_,
        by simpa [real, realOf, realBank, hr] using hBMeta.2.2.2.1,
        by simpa [real, realOf, realBank, hr] using hBMeta.2.2.2.2⟩
      · by_cases hid : id < cap κ
        · simp only [hid, ↓reduceIte]
          dsimp only [bCur, recvFinishBank, ideal', recvFinishIdeal, ComOTState.setOT]
          cases hOut : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
          | some _ => simp [real, realOf, realBank, hr, hid]
          | none =>
            simp only [Option.isNone_none, ↓reduceIte]
            by_cases hEq : id = d.slotOut
            · subst hEq
              simp
            · simp [Function.update_of_ne hEq, real, realOf, realBank, hr, hid]
        · dsimp only [ideal']
          simp only [hid, ↓reduceIte, hSF.bitsGe id hid, hEffScr _ hr id]
          dsimp only [bCur, recvFinishBank]
          have hne : id ≠ d.slotOut := fun h => hid (h ▸ hRVal.2.1)
          cases (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut <;>
            simp [Function.update_of_ne hne, real, realOf, realBank, hr, hid]
      · rw [hBMeta.2.2.1, hBXor]
        exact realBank_opened_update_nonUser hr τ hLfNU _
    · rw [Function.update_of_ne hpr]
      dsimp only [real, realOf]
      unfold realBank
      by_cases hpC : p ∈ C
      · simp [hpC, sim', hSF.bankOther p hpr]
      · simp only [hpC, ↓reduceIte, sim', ideal', hSF.bankOther p hpr, hP.idBankOther p hpr,
          HComState.mk.injEq, true_and, and_true]
        funext id
        by_cases hid : id < cap κ
        · simp [hid]
        · simp only [hid, ↓reduceIte]
          congr 2
          exact (hEffScr p hpC id).symm
  have hFot : real.fot = (realOf C (cap κ) (otCap κ) κ sim' ideal' track τ).fot := by
    funext dir sid
    dsimp only [real, realOf, sim', ideal']
    unfold realFotEntry
    simp only [hSF.simFOT]
    cases hF : s1.simFOT dir sid with
    | none => rfl
    | some st =>
      simp only [Option.map_some, Option.some.injEq]
      by_cases hRng : (decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
          decide (sid.idx < privRep κ)) = true
      · simp only [hRng, ↓reduceIte]
        congr 1
        · by_cases hd : dir ∈ C
          · simp [hd]
          · simp [hd, hP.effA_eq dir sid.otId _ _ hd]
        · by_cases hr' : (1 - dir) ∈ C
          · simp [hr']
          · simp [hr', hP.effB_eq dir sid.otId _ hr']
      · simp only [hRng, Bool.false_eq_true, ↓reduceIte]
  cases hR : realOf C (cap κ) (otCap κ) κ sim' ideal' track τ
  rw [hR] at hHyb hHCom hFot
  exact (RealFlatState.mk.injEq ..).mpr ⟨hHyb, hHCom, hFot⟩

/-! ### `recvFinish` intertwining (`midKernel_step_recvFinish`) -/

/-- Exact `0`-error single-step `midKernel` intertwining on outer `recvFinish` queries. -/
theorem midKernel_step_recvFinish (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId slot0 slot1 : ℕ) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s) :
    (midKernel cap otCap κ C s).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle
            (.inr (.inr (.outer (.recvFinish sender otId slot0 slot1))))).run s₁)) =
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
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
      exact SimRecvPhase.noConfusion
        ((hInv1.outOfRangeIdle sender otId (by omega)).2.1.symm.trans hph)
    have hR0 := hInv1.recvSlot sender hr otId hot
    have hRSub := hR0.dataSub d (by simp [hph, SimRecvPhase.data?])
    have hRVal := hR0.idealSubValid _ hRSub
    have hDBitTr : (track sender otId).rDBit = d.dBit :=
      (hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])).2.2.2.2.2.2.2 hph
    let rdOf (τ : FullTape (otCap κ) κ) := realRecvData C (cap κ) κ sender otId s1 ideal
      (track sender otId) (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
      (majWidth κ + (majCircuit κ).gates.length)
    have hPh (τ) : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase sender otId =
        .stage6Finish (rdOf τ) := by simp [rdOf, realOf, realRecvPhase, hr, hph]
    have hRDF (τ) : (rdOf τ).slotOut = d.slotOut ∧ (rdOf τ).slotC = d.slotC ∧
        (rdOf τ).cSBits = d.cSBits ∧ (rdOf τ).cRBits = d.cRBits ∧
        (rdOf τ).deltaBits = d.deltaBits := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hCondEq (τ) : (decide (slot0 < cap κ) && decide (slot1 < cap κ) && (if sender ∈ C then
        true else (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderAnn sender otId ==
          some ⟨slot0, slot1, d.slotOut⟩)) =
        (decide (slot0 < cap κ) && decide (slot1 < cap κ) && (if sender ∈ C then true
         else s1.simSenderAnn sender otId == some ⟨slot0, slot1, d.slotOut⟩)) := by
      by_cases hsC : sender ∈ C <;> simp [realOf, hsC, hAnnS, hot]
    by_cases hCond : (decide (slot0 < cap κ) && decide (slot1 < cap κ) &&
        (if sender ∈ C then true
         else s1.simSenderAnn sender otId == some ⟨slot0, slot1, d.slotOut⟩)) = true
    · simp only [hCond, ↓reduceIte]
      have ⟨⟨h0, h1⟩, hAuth⟩ : (slot0 < cap κ ∧ slot1 < cap κ) ∧
          (sender ∉ C → s1.simSenderAnn sender otId = some ⟨slot0, slot1, d.slotOut⟩) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        exact ⟨hCond.1, fun hns => by simpa [hns] using hCond.2⟩
      let surv0 := survSide κ d.cSBits d.cRBits 0
      let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
      let le0 := eOpenList (cap κ) κ otId surv0 delta0 d.dBit slot0
      let le1 := eOpenList (cap κ) κ otId surv0 delta0 (!d.dBit) slot1
      have hDBitReal (τ) : ((rdOf τ).uBit ^^ (rdOf τ).cBit) = d.dBit := by
        have hDTr : (track sender otId).rOpenedD = true := by simpa [hph] using hR0.rOpenedDEq
        simp only [rdOf, realRecvData, effU, hDTr, hDBitTr, idealChoiceBit, hRSub, ↓reduceIte]
        cases ((ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotC).getD false <;>
          cases d.dBit <;> rfl
      have hAb1 (b ab : Bool) (o : Option HComAndOutput) (ho : (o == some .aborted) = false) :
          ((if b then o else if ab then some .aborted else none) == some .aborted) =
            (!b && ab) := by cases b <;> cases ab <;> simp [ho]
      have hNoAbOp (l : List ℕ) (o : Option Bool) :
          (o.map (HComAndOutput.openedLin l) == some .aborted) = false := by cases o <;> rfl
      have hQCom := @recv_queryCommit_eq C cap otCap κ s1 ideal track sender
      have hQOp (br : Bool) (sl : ℕ) (τ) := realHCom_queryOpen_eq (C := C) (cap := cap)
        (otCap := otCap) (κ := κ) (sim := s1) (ideal := ideal) (track := track) sender
        (eOpenList_not_user (cap κ) κ otId surv0 delta0 br sl) τ
      dsimp only [surv0, delta0] at hQOp
      let abCond := (!sBank.comDelivered slot0 && sBank.aborted) ||
        (!sBank.comDelivered slot1 && sBank.aborted) ||
        (!sBank.openDelivered le0 && sBank.aborted) || (!sBank.openDelivered le1 && sBank.aborted)
      let delCond := sBank.comDelivered slot0 && sBank.comDelivered slot1 &&
        sBank.openDelivered le0 && sBank.openDelivered le1
      by_cases hAb : abCond = true
      · dsimp only [abCond, sBank, le0, le1, surv0, delta0] at hAb
        simp only [hAb, ↓reduceIte, runWith_recv_abort sender otId, PMF.pure_bind,
          ← PMF.bind_pure_comp, Function.comp_def]
        refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
        simp only [handleRecvFinish, hPh τ, (hRDF τ).1, hCondEq τ, hCond, hDBitReal τ,
          (hRDF τ).2.2.1, (hRDF τ).2.2.2.1, (hRDF τ).2.2.2.2, ProbOracleComp.runWith_bind,
          realSubOracle_qHCom hr, hQCom slot0 τ, hQCom slot1 τ, hQOp d.dBit slot0 τ,
          hQOp (!d.dBit) slot1 τ,
          hAb1 _ _ (some (.committed slot0)) rfl, hAb1 _ _ (some (.committed slot1)) rfl,
          hAb1 _ _ _ (hNoAbOp _ _), hAb, ↓reduceIte, PMF.pure_bind, ProbOracleComp.runWith_pure,
          realOf_recv_abort hr otId τ]
      · have hAbF : abCond = false := Bool.eq_false_iff.mpr hAb
        dsimp only [abCond, sBank, le0, le1, surv0, delta0] at hAbF
        simp only [hAbF, Bool.false_eq_true, ↓reduceIte]
        by_cases hDel : delCond = true
        · simp only [show delCond = true from hDel, delCond, sBank, le0, le1, surv0, delta0,
            ↓reduceIte]
          simp only [delCond, Bool.and_eq_true] at hDel
          rcases hDel with ⟨⟨⟨hD0, hD1⟩, hE0⟩, hE1⟩
          obtain ⟨e0, he0⟩ :=
            Option.isSome_iff_exists.mp ((hInv1.bankRel sender).openDelOpened le0 hE0)
          obtain ⟨e1, he1⟩ :=
            Option.isSome_iff_exists.mp ((hInv1.bankRel sender).openDelOpened le1 hE1)
          have hRC := runWith_recvFinish_commit hInv1 hr hot h0 h1 hph hAuth hD0 hD1
          dsimp only [sBank, le0, le1, surv0, delta0] at hD0 hD1 hE0 hE1 he0 he1
          simp only [he0, he1]
          let mkS (ok' : Bool) : ComOTSimState :=
            ((if ((s1.simHCom.hcom.bank (1 - sender)).bits d.slotOut).isNone then
                s1.commitSlot (1 - sender) d.slotOut false else s1).openSlot (1 - sender)
              (finalCheckList (cap κ) κ otId d.slotOut d.slotC e0 e1)
              (if ok' then e0 else !e0)).setRecv sender otId (.done slot0 slot1 d.slotOut)
          have hSimRun : ProbOracleComp.runWith (idealPureOracle C) (do
              let _ ← if sender ∈ C then queryNet (.inl (sender, .comOTSend otId slot0 slot1
                d.slotOut)) else pure (.inl none)
              let _ ← queryNet (.inr (.deliverRecvOT sender otId))
              let rMatch ← queryNet (.inr (.commitOutOT sender otId))
              return (ComOTNetR.ack, mkS (match rMatch with
                | .inr (.outMatch (some b)) => b | _ => true))) ideal =
              PMF.pure ((.ack, mkS (recvFinishOk ideal sender slot0 slot1 d.slotC d.slotOut)),
                recvFinishIdeal ideal sender otId slot0 slot1 d.slotC d.slotOut) := by
            have hM := congrArg (PMF.map fun (ok', id') => ((ComOTNetR.ack, mkS ok'), id')) hRC
            rw [PMF.pure_map] at hM
            refine Eq.trans ?_ hM
            by_cases hsC : sender ∈ C <;>
              simp only [hsC, ↓reduceIte, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_bind, PMF.pure_map] <;> rfl
          erw [hSimRun, PMF.pure_bind, ← PMF.bind_pure_comp]
          refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
          have hSound := recv_finish_sound hInv1 hr hot h0 h1 hph he0 he1 τ
          have hZReal : ((rdOf τ).wireVals (majCircuit κ).outWire ^^ if (rdOf τ).cBit then e1
              else e0) = recvFinishZ ideal sender slot0 slot1 d.slotC := by
            simpa [rdOf, realRecvData, (majCircuit_wf κ).2.2, idealChoiceBit, hRSub,
              recvFinishZ] using hSound
          have hPB : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.proverBits (1 - sender)
              d.slotOut = (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut := by
            simp [realOf, hr, hRVal.2.1]
          have hOL := recvFinish_openLf hInv1 hr hot hph (e0 := e0) (e1 := e1) τ hSound
          have hFlat := recvFinish_flat_eq hInv1 hr hot hph hAuth e0 e1 τ hOL.2
          simp only [handleRecvFinish, hPh τ, (hRDF τ).1, (hRDF τ).2.1, hCondEq τ, hCond,
            hDBitReal τ, (hRDF τ).2.2.1, (hRDF τ).2.2.2.1, (hRDF τ).2.2.2.2,
            ProbOracleComp.runWith_bind, realSubOracle_qHCom hr,
            hQCom slot0 τ, hQCom slot1 τ, hQOp d.dBit slot0 τ, hQOp (!d.dBit) slot1 τ,
            hAb1 _ _ (some (.committed slot0)) rfl, hAb1 _ _ (some (.committed slot1)) rfl,
            hAb1 _ _ _ (hNoAbOp _ _), hAbF, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
          simp only [hD0, hD1, hE0, hE1, he0, he1, Option.map_some, ↓reduceIte, hZReal, hPB]
          cases hOut : (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut with
          | none =>
            have hStep1 : HComAndState.stepInput (1 - sender)
                (.commit d.slotOut (recvFinishZ ideal sender slot0 slot1 d.slotC))
                (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom =
                (none, ⟨⟨Function.update
                  (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank (1 - sender)
                  (recvFinishBank ideal sender slot0 slot1 d.slotC d.slotOut
                    ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank (1 - sender)))⟩,
                  (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.andSlots⟩) := by
              have hlt : d.slotOut < cap κ := hRVal.2.1
              simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, realOf,
                realBank, hr, (hInv1.bankRel (1 - sender)).simCap, hlt,
                Nat.lt_add_right _ hlt, hOut, recvFinishBank]
            simp only [Option.isNone_none, ↓reduceIte, ProbOracleComp.runWith_bind,
              realSubOracle_qHCom hr, hStep1, PMF.pure_bind]
            simp only [PMF.pure_bind, HComAndState.stepInput, HCom2State.stepInput,
              HComState.stepSender, Function.update_self, hOL.1, ↓reduceIte, Function.update_idem,
              ProbOracleComp.runWith_pure, PMF.pure_map]
            exact congrArg (PMF.pure ∘ fun s => (_, packReal cap otCap κ C s))
              (by simpa only [mkS, recvFinishHyb, recvFinishSim, recvFinishIdeal, recvFinishOk,
                hOut, Option.isNone_none, ↓reduceIte] using hFlat)
          | some b' =>
            have hOL1 := by
              simpa only [recvFinishBank, hOut, Option.isNone_some, Bool.false_eq_true,
                ↓reduceIte] using hOL.1
            simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, HComAndState.stepInput,
              HCom2State.stepInput, HComState.stepSender, hOL1, PMF.pure_bind,
              ProbOracleComp.runWith_pure, PMF.pure_map]
            exact congrArg (PMF.pure ∘ fun s => (_, packReal cap otCap κ C s))
              (by simpa only [mkS, recvFinishHyb, recvFinishBank, recvFinishSim, recvFinishIdeal,
                recvFinishOk, hOut, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] using hFlat)
        · have hDelF : delCond = false := Bool.eq_false_iff.mpr hDel
          dsimp only [delCond, sBank, le0, le1, surv0, delta0] at hDelF
          have hNotAb : (s1.simHCom.hcom.bank sender).aborted = false := by
            cases h5 : (s1.simHCom.hcom.bank sender).aborted <;> simp_all
          simp only [hDelF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
          refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
          simp only [handleRecvFinish, hPh τ, (hRDF τ).1, hCondEq τ, hCond, hDBitReal τ,
            (hRDF τ).2.2.1, (hRDF τ).2.2.2.1, (hRDF τ).2.2.2.2, ProbOracleComp.runWith_bind,
            realSubOracle_qHCom hr, hQCom slot0 τ, hQCom slot1 τ, hQOp d.dBit slot0 τ,
            hQOp (!d.dBit) slot1 τ,
            hNotAb, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
          simp only [Bool.and_eq_false_iff] at hDelF
          rcases hDelF with ((hF | hF) | hF) | hF <;> simp [hF, ProbOracleComp.runWith_pure]
    · have hCondF := Bool.eq_false_iff.mpr hCond
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
      refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
      simp only [handleRecvFinish, hPh τ, (hRDF τ).1, hCondEq τ, hCondF, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind]
  | _ =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
    refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
    simp only [handleRecvFinish]
    cases hRPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase sender otId with
    | stage6Finish rd =>
      simp only [realOf, realRecvPhase, hr, ↓reduceIte, hph] at hRPh
      first
      | cases hRPh
      | (cases hSub : (ideal.otSlots sender otId).recvSub <;> rw [hSub] at hRPh <;> cases hRPh)
    | _ => simp [ProbOracleComp.runWith_pure]

end Cslib.Crypto.Protocols.UC
