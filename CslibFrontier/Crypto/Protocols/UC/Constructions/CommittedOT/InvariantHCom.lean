/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantParty
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantFrame
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantParty
import CslibFrontier.Tactic.UpdateSimp

/-!
# Invariant Preservation: Slot-`0` (`fHComAnd`) Subroutine Channel

This internal proof-support module proves `runWith_simHandleHComSub`, establishing that `GoodInv`
is preserved under all slot-`0` (`fHComAnd`) corrupt party-port inputs and backdoor commands.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Shared frame lemmas for `fHComAnd` metadata / `andSlots` updates -/

private theorem GoodInv.of_hcomMeta_unchanged {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track)
    (hFOT : sim'.simFOT = sim.simFOT) (hAB : sim'.simABits = sim.simABits)
    (hS : sim'.simSender = sim.simSender) (hR : sim'.simRecv = sim.simRecv)
    (hSA : sim'.simSenderAnn = sim.simSenderAnn) (hRA : sim'.simRecvAnn = sim.simRecvAnn)
    (hCR : sim'.simSentCoinR = sim.simSentCoinR)
    (hOT : ideal'.otSlots = ideal.otSlots) (hOtCap : ideal'.otCap = ideal.otCap)
    (hSimBits : ∀ q, (sim'.simHCom.hcom.bank q).bits = (sim.simHCom.hcom.bank q).bits)
    (hSimOpen : ∀ q, (sim'.simHCom.hcom.bank q).opened = (sim.simHCom.hcom.bank q).opened)
    (hIdBits : ∀ q, (ideal'.hcomAnd.hcom.bank q).bits = (ideal.hcomAnd.hcom.bank q).bits)
    (hVerMono : ∀ q d' a' b', sim.simHCom.andSlots q d' = .verified a' b' →
      sim'.simHCom.andSlots q d' = .verified a' b')
    (hBank : ∀ q, BankRel C (cap κ) (otCap κ) κ q sim' ideal') :
    GoodInv C cap otCap κ sim' ideal' track :=
  { otCapEq := hOtCap.trans hInv.otCapEq
    bankRel := hBank
    fotRel :=
      { delNotAborted := by rw [hFOT]; exact hInv.fotRel.delNotAborted
        delHasBoth := by rw [hFOT]; exact hInv.fotRel.delHasBoth
        honestSenderInRange := by rw [hFOT, hS]; exact hInv.fotRel.honestSenderInRange
        honestSenderOutOfRange := by rw [hFOT]; exact hInv.fotRel.honestSenderOutOfRange
        honestRecvInRange := by rw [hFOT, hR]; exact hInv.fotRel.honestRecvInRange
        honestRecvOutOfRange := by rw [hFOT]; exact hInv.fotRel.honestRecvOutOfRange
        corruptRecvDeliveredABit := by rw [hFOT, hAB]; exact hInv.fotRel.corruptRecvDeliveredABit
        simABitsKnown := fun dir hdir otId hot j hj k hk side β hSome => by
          rw [hAB] at hSome; rw [hFOT, hSimBits]
          exact hInv.fotRel.simABitsKnown dir hdir otId hot j hj k hk side β hSome }
    senderSlot := fun s hs ot hot =>
      (hInv.senderSlot s hs ot hot).of_bank_monotone (by rw [hS]) (by rw [hSA]) (by rw [hCR])
        (by rw [hAB]) (fun _ _ _ => by rw [hFOT]) (congrFun (congrFun hOT s) ot) rfl
        (fun j _ => congrFun (hIdBits s) j) (fun j _ => congrFun (hIdBits (1 - s)) j)
        (fun j _ => congrFun (hSimBits (1 - s)) j) (fun _ l v _ ho => by rw [hSimOpen]; exact ho)
        (fun _ l _ => congrFun (hSimOpen _) l) (fun l _ => congrFun (hSimOpen s) l)
        (fun _ d' a' b' hv => hVerMono (1 - s) d' a' b' hv)
        (fun hC hPast => corruptRecv_uSlot_isSome hInv hs hC hot hPast)
    recvSlot := fun s hr ot hot =>
      (hInv.recvSlot s hr ot hot).of_bank_monotone (by rw [hR]) (by rw [hRA]) (by rw [hS])
        (by rw [hCR]) (fun _ _ _ _ => by rw [hFOT]) (congrFun (congrFun hOT s) ot) rfl
        (fun j _ => congrFun (hIdBits (1 - s)) j) (fun j _ => congrFun (hSimBits s) j)
        (fun l v _ ho => by rw [hSimOpen]; exact ho) (fun l _ => congrFun (hSimOpen _) l)
        (fun _ _ hy => by rw [hSimBits] at hy; exact hy)
    corruptSenderIdle := by rw [hS, hSA]; exact hInv.corruptSenderIdle
    corruptRecvIdle := by rw [hR, hRA, hCR]; exact hInv.corruptRecvIdle
    outOfRangeIdle := fun s ot hge => by
      rw [hS, hSA, hR, hRA, hOT, hCR]; exact hInv.outOfRangeIdle s ot hge }

private theorem BankRel.of_andSlots_change {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState}
    (hbP : BankRel C c oc κ p sim ideal)
    (hSimHCom : sim'.simHCom.hcom = sim.simHCom.hcom)
    (hIdHCom : ideal'.hcomAnd.hcom = ideal.hcomAnd.hcom)
    (hS : sim'.simSender p = sim.simSender p) (hR : sim'.simRecv (1 - p) = sim.simRecv (1 - p))
    (hCAH : p ∈ C → ∀ d' a' b', (sim'.simHCom.andSlots p d' = .pending a' b' ∨
      sim'.simHCom.andSlots p d' = .verified a' b') → sim.simHCom.andHolds p a' b' d' = true)
    (hCAU : p ∈ C → ∀ d' < c,
      (sim'.simHCom.andSlots p d' = ideal'.hcomAnd.andSlots p d' ∧
        ∀ a' b', (sim'.simHCom.andSlots p d' = .pending a' b' ∨
          sim'.simHCom.andSlots p d' = .verified a' b') → a' < c ∧ b' < c) ∨
      (ideal'.hcomAnd.andSlots p d' = .idle ∧
        ∃ a' b', ¬(a' < c ∧ b' < c) ∧ (sim'.simHCom.andSlots p d' = .pending a' b' ∨
          sim'.simHCom.andSlots p d' = .verified a' b')))
    (hHAU : p ∉ C → ∀ d' < c,
      (∀ a' b', sim'.simHCom.andSlots p d' = .verified a' b' ↔
        ideal'.hcomAnd.andSlots p d' = .verified a' b') ∧
      (sim'.simHCom.andSlots p d' = .aborted ↔ ideal'.hcomAnd.andSlots p d' = .aborted) ∧
      (∀ a' b', sim'.simHCom.andSlots p d' = .pending a' b' →
        ideal'.hcomAnd.andSlots p d' = .pending a' b')) :
    BankRel C c oc κ p sim' ideal' where
  simCap := by rw [hSimHCom]; exact hbP.simCap
  idealCap := by rw [hIdHCom]; exact hbP.idealCap
  abortedEq := by rw [hSimHCom, hIdHCom]; exact hbP.abortedEq
  comDelUser j hj := by rw [hSimHCom, hIdHCom]; exact hbP.comDelUser j hj
  openDelUser l hl := by rw [hSimHCom, hIdHCom]; exact hbP.openDelUser l hl
  simBitsLt j hj := by rw [hSimHCom] at hj; exact hbP.simBitsLt j hj
  idealBitsLt j hj := by rw [hIdHCom] at hj; exact hbP.idealBitsLt j hj
  comDelBits j hj := by rw [hSimHCom] at hj ⊢; exact hbP.comDelBits j hj
  openDelOpened l hl := by rw [hSimHCom] at hl ⊢; exact hbP.openDelOpened l hl
  idealComDelBits j hj := by rw [hIdHCom] at hj ⊢; exact hbP.idealComDelBits j hj
  idealOpenDelOpened l hl := by rw [hIdHCom] at hl ⊢; exact hbP.idealOpenDelOpened l hl
  idealOpenedXor l v hv := by rw [hIdHCom] at hv ⊢; exact hbP.idealOpenedXor l v hv
  corruptBits hC j hj := by rw [hSimHCom, hIdHCom]; exact hbP.corruptBits hC j hj
  corruptOpened hC l hl := by rw [hSimHCom, hIdHCom]; exact hbP.corruptOpened hC l hl
  corruptOpenedXor hC l v hv := by rw [hSimHCom] at hv ⊢; exact hbP.corruptOpenedXor hC l v hv
  corruptAndHolds hC d' a' b' h := by
    simpa only [HComAndState.andHolds, hSimHCom] using hCAH hC d' a' b' h
  corruptAndUser := hCAU
  honestBitsSub hNC j hj h := by
    rw [hSimHCom] at h; rw [hIdHCom]; exact hbP.honestBitsSub hNC j hj h
  honestOpenedSub hNC l v hl hv := by
    rw [hSimHCom] at hv; rw [hIdHCom]; exact hbP.honestOpenedSub hNC l v hl hv
  honestAndUser := hHAU
  honestScratchBits hNC j hge hlt exp hexp := by
    rw [hSimHCom]; rw [congrFun hS _, congrFun hR _] at hexp
    exact hbP.honestScratchBits hNC j hge hlt exp hexp

/-! ### Slot-`0` corrupt party-port inputs (`commit`, `openLin`, `proveAnd`) -/

private theorem bankRel_hcomSub_commit {C : Finset (Fin 2)} {c oc κ : ℕ} {i : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hbI : BankRel C c oc κ i sim ideal)
    (hi : i ∈ C) {id : ℕ} (hidExt : id < c + oc * comOTStride κ) (b : Bool)
    (hNone : (sim.simHCom.hcom.bank i).bits id = none) :
    let sim' : ComOTSimState :=
      { sim with simHCom := (sim.simHCom.stepInput i (.commit id b)).2 }
    let ideal' := if id < c then (ideal.stepInput i (.commit id b)).2 else ideal
    BankRel C c oc κ i sim' ideal' := by
  intro sim' ideal'
  have hSimB : sim'.simHCom.hcom.bank i = { sim.simHCom.hcom.bank i with
      bits := Function.update (sim.simHCom.hcom.bank i).bits id (some b) } := by
    simp [sim', HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hbI.simCap,
      hidExt, hNone]
  have hIdB : ideal'.hcomAnd.hcom.bank i = if id < c then { ideal.hcomAnd.hcom.bank i with
        bits := Function.update (ideal.hcomAnd.hcom.bank i).bits id (some b) }
      else ideal.hcomAnd.hcom.bank i := by
    by_cases hid : id < c
    · have hIdN : (ideal.hcomAnd.hcom.bank i).bits id = none := by
        rw [← hbI.corruptBits hi id hid]; exact hNone
      simp [ideal', hid, ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
        HCom2State.stepInput, HComState.stepSender, hbI.idealCap, hIdN]
    · simp [ideal', hid]
  have hSimExt : ∀ j, ((sim.simHCom.hcom.bank i).bits j).isSome = true →
      (sim'.simHCom.hcom.bank i).bits j = (sim.simHCom.hcom.bank i).bits j := fun j hj => by
    rw [hSimB]; exact Function.update_of_ne (fun h => by subst h; simp [hNone] at hj) _ _
  have hIdExt : ∀ j, ((ideal.hcomAnd.hcom.bank i).bits j).isSome = true →
      (ideal'.hcomAnd.hcom.bank i).bits j = (ideal.hcomAnd.hcom.bank i).bits j := fun j hj => by
    rw [hIdB]; split_ifs with hid
    · have hIdN : (ideal.hcomAnd.hcom.bank i).bits id = none := by
        rw [← hbI.corruptBits hi id hid]; exact hNone
      exact Function.update_of_ne (fun h => by subst h; simp [hIdN] at hj) _ _
    · rfl
  have hSimA : sim'.simHCom.andSlots = sim.simHCom.andSlots := by
    simp [sim', HComAndState.stepInput]
  have hIdA : ideal'.hcomAnd.andSlots = ideal.hcomAnd.andSlots := by
    by_cases hid : id < c <;> simp [ideal', hid, ComOTState.stepInput, ComOTState.stepHComAnd,
      HComAndState.stepInput]
  refine
    { simCap := by rw [hSimB]; exact hbI.simCap
      idealCap := by rw [hIdB]; split_ifs <;> exact hbI.idealCap
      abortedEq := by rw [hSimB, hIdB]; split_ifs <;> exact hbI.abortedEq
      comDelUser := fun j hj => by rw [hSimB, hIdB]; split_ifs <;> exact hbI.comDelUser j hj
      openDelUser := fun l hl => by rw [hSimB, hIdB]; split_ifs <;> exact hbI.openDelUser l hl
      simBitsLt := fun j hj => by
        rw [hSimB] at hj; dsimp only at hj; by_cases hji : j = id
        · subst hji; exact hidExt
        · rw [Function.update_of_ne hji] at hj; exact hbI.simBitsLt j hj
      idealBitsLt := fun j hj => by
        rw [hIdB] at hj; split_ifs at hj with hid
        · dsimp only at hj; by_cases hji : j = id
          · subst hji; exact hid
          · rw [Function.update_of_ne hji] at hj; exact hbI.idealBitsLt j hj
        · exact hbI.idealBitsLt j hj
      comDelBits := fun j hj => by
        rw [hSimB] at hj; have h1 := hbI.comDelBits j hj; rw [hSimExt j h1]; exact h1
      openDelOpened := fun l hl => by rw [hSimB] at hl ⊢; exact hbI.openDelOpened l hl
      idealComDelBits := fun j hj => by
        have hj' : (ideal.hcomAnd.hcom.bank i).comDelivered j = true := by
          rw [hIdB] at hj; split_ifs at hj <;> exact hj
        have h1 := hbI.idealComDelBits j hj'; rw [hIdExt j h1]; exact h1
      idealOpenDelOpened := fun l hl => by
        rw [hIdB] at hl ⊢; split_ifs at hl ⊢ <;> exact hbI.idealOpenDelOpened l hl
      idealOpenedXor := realOpenedXor_of_bits_ext hbI.idealOpenedXor hIdExt
        (fun l v hv => Or.inl (by rw [hIdB] at hv; split_ifs at hv <;> exact hv))
      corruptBits := fun _ j hj => by
        rw [hSimB, hIdB]; by_cases hid : id < c
        · simp only [hid, ↓reduceIte]; by_cases hji : j = id
          · subst hji; simp
          · update_simp using hbI.corruptBits hi j hj
        · simp only [hid, ↓reduceIte]; update_simp using hbI.corruptBits hi j hj
      corruptOpened := fun _ l hl => by
        rw [hSimB, hIdB]; split_ifs <;> exact hbI.corruptOpened hi l hl
      corruptOpenedXor := fun _ => realOpenedXor_of_bits_ext (hbI.corruptOpenedXor hi) hSimExt
        (fun l v hv => Or.inl (by rw [hSimB] at hv; exact hv))
      corruptAndHolds := fun _ idD idA idB h => by
        rw [hSimA] at h; have hh := hbI.corruptAndHolds hi idD idA idB h
        unfold HComAndState.andHolds bitsAndHolds at hh ⊢
        cases hA : (sim.simHCom.hcom.bank i).bits idA <;>
          cases hB : (sim.simHCom.hcom.bank i).bits idB <;>
          cases hD : (sim.simHCom.hcom.bank i).bits idD <;> simp [hA, hB, hD] at hh
        rw [hSimExt idA (by simp [hA]), hSimExt idB (by simp [hB]), hSimExt idD (by simp [hD]),
          hA, hB, hD]; simpa using hh
      corruptAndUser := fun _ idD hidD => by rw [hSimA, hIdA]; exact hbI.corruptAndUser hi idD hidD
      honestBitsSub := fun hNC => absurd hi hNC, honestOpenedSub := fun hNC => absurd hi hNC
      honestAndUser := fun hNC => absurd hi hNC, honestScratchBits := fun hNC => absurd hi hNC }

private theorem goodInv_hcomSub_commit_fire {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∈ C)
    {id : ℕ} (hidExt : id < cap κ + otCap κ * comOTStride κ) (b : Bool)
    (hNone : (sim.simHCom.hcom.bank i).bits id = none) :
    let sim' : ComOTSimState := { sim with simHCom := (sim.simHCom.stepInput i (.commit id b)).2 }
    let ideal' := if id < cap κ then (ideal.stepInput i (.commit id b)).2 else ideal
    GoodInv C cap otCap κ sim' ideal' track := by
  intro sim' ideal'
  have hbI := hInv.bankRel i
  have hSimB : sim'.simHCom.hcom.bank i = { sim.simHCom.hcom.bank i with
      bits := Function.update (sim.simHCom.hcom.bank i).bits id (some b) } := by
    simp [sim', HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hbI.simCap,
      hidExt, hNone]
  have hSimB_ne : ∀ q ≠ i, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q := fun q hq => by
    simp [sim', HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hbI.simCap,
      hidExt, hNone, Function.update_of_ne hq]
  have hIdB_ne : ∀ q ≠ i, ideal'.hcomAnd.hcom.bank q = ideal.hcomAnd.hcom.bank q := fun q hq => by
    by_cases hid : id < cap κ
    · have hIdN : (ideal.hcomAnd.hcom.bank i).bits id = none := by
        rw [← hbI.corruptBits hi id hid]; exact hNone
      simp [ideal', hid, ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
        HCom2State.stepInput, HComState.stepSender, hbI.idealCap, hIdN, Function.update_of_ne hq]
    · simp [ideal', hid]
  have hSimExt : ∀ q j, ((sim.simHCom.hcom.bank q).bits j).isSome = true →
      (sim'.simHCom.hcom.bank q).bits j = (sim.simHCom.hcom.bank q).bits j := fun q j hj => by
    by_cases hqi : q = i
    · subst hqi; rw [hSimB]
      exact Function.update_of_ne (fun h => by subst h; simp [hNone] at hj) _ _
    · rw [hSimB_ne q hqi]
  have hIdExt : ∀ q j, ((ideal.hcomAnd.hcom.bank q).bits j).isSome = true →
      (ideal'.hcomAnd.hcom.bank q).bits j = (ideal.hcomAnd.hcom.bank q).bits j := fun q j hj => by
    by_cases hqi : q = i
    · subst hqi; by_cases hid : id < cap κ
      · have hIdN : (ideal.hcomAnd.hcom.bank q).bits id = none := by
          rw [← hbI.corruptBits hi id hid]; exact hNone
        simp only [ideal', hid, ↓reduceIte, ComOTState.stepInput, ComOTState.stepHComAnd,
          HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hbI.idealCap, hIdN,
          Option.isNone_none, Bool.and_true, Function.update_self]
        exact Function.update_of_ne (fun h => by subst h; simp [hIdN] at hj) _ _
      · simp [ideal', hid]
    · rw [hIdB_ne q hqi]
  have hOT : ideal'.otSlots = ideal.otSlots := by
    by_cases hid : id < cap κ <;> simp [ideal', hid, ComOTState.stepInput, ComOTState.stepHComAnd]
  have hOpenEq : ∀ q, (sim'.simHCom.hcom.bank q).opened = (sim.simHCom.hcom.bank q).opened :=
    fun q => by
      by_cases hqi : q = i
      · subst hqi; rw [hSimB]
      · rw [hSimB_ne q hqi]
  refine
    { otCapEq := by by_cases hid : id < cap κ <;> simp [ideal', hid, ComOTState.stepInput,
        ComOTState.stepHComAnd, hInv.otCapEq]
      bankRel := fun q => by
        by_cases hqi : q = i
        · subst hqi; exact bankRel_hcomSub_commit hbI hi hidExt b hNone
        · exact (hInv.bankRel q).congr (hSimB_ne q hqi) (hIdB_ne q hqi)
            (by simp [sim', HComAndState.stepInput])
            (by by_cases hid : id < cap κ <;> simp [ideal', hid, ComOTState.stepInput,
              ComOTState.stepHComAnd, HComAndState.stepInput]) rfl rfl
      fotRel :=
        { hInv.fotRel with
          simABitsKnown := fun dir hdir otId hot j hj k hk side β hSome => by
            rcases hInv.fotRel.simABitsKnown dir hdir otId hot j hj k hk side β hSome with
              h1 | ⟨h2, h3⟩
            · exact Or.inl h1
            · refine Or.inr ⟨h2, h3.imp (fun h => h) fun ⟨hC, hSide, hβ⟩ => ⟨hC, hSide, ?_⟩⟩
              have hbSome := ((hInv.senderSlot dir hdir otId hot).afterWaitRecvRot hC j hj k hk side
                (Or.inr (by omega))).1
              rw [hSimExt (1 - dir) _ hbSome]; exact hβ }
      senderSlot := fun s hs ot hot =>
        (hInv.senderSlot s hs ot hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ => rfl)
          (congrFun (congrFun hOT s) ot) rfl (hIdExt s) (hIdExt (1 - s)) (hSimExt (1 - s))
          (fun _ _ _ _ ho => by rw [hOpenEq]; exact ho) (fun _ _ _ => congrFun (hOpenEq _) _)
          (fun _ _ => congrFun (hOpenEq _) _)
          (fun _ _ _ _ h => by simpa [sim', HComAndState.stepInput] using h)
          (fun hC hPast => corruptRecv_uSlot_isSome hInv hs hC hot hPast)
      recvSlot := fun s hr ot hot =>
        (hInv.recvSlot s hr ot hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ _ => rfl)
          (congrFun (congrFun hOT s) ot) rfl (hIdExt (1 - s)) (hSimExt s)
          (fun _ _ _ ho => by rw [hOpenEq]; exact ho) (fun _ _ => congrFun (hOpenEq _) _)
          (fun _ _ hy => by rw [hSimB_ne (1 - s) (fun h => hr (h ▸ hi))] at hy; exact hy)
      corruptSenderIdle := hInv.corruptSenderIdle, corruptRecvIdle := hInv.corruptRecvIdle
      outOfRangeIdle := fun s ot hge => by rw [hOT]; exact hInv.outOfRangeIdle s ot hge }

private theorem goodInv_hcomSub_commit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∈ C) (id : ℕ) (b : Bool) :
    let sim' : ComOTSimState := { sim with simHCom := (sim.simHCom.stepInput i (.commit id b)).2 }
    let ideal' := if id < cap κ then (ideal.stepInput i (.commit id b)).2 else ideal
    GoodInv C cap otCap κ sim' ideal' track := by
  intro sim' ideal'
  have hbI := hInv.bankRel i
  by_cases hFire : id < cap κ + otCap κ * comOTStride κ ∧ (sim.simHCom.hcom.bank i).bits id = none
  · exact goodInv_hcomSub_commit_fire hInv hi hFire.1 b hFire.2
  · have hSimEq : sim' = sim := by
      have hcond : (id < cap κ + otCap κ * comOTStride κ &&
          ((sim.simHCom.hcom.bank i).bits id).isNone) = false := by
        rw [Bool.and_eq_false_iff]; by_cases h1 : id < cap κ + otCap κ * comOTStride κ
        · right
          cases h : (sim.simHCom.hcom.bank i).bits id with
          | none => exact absurd ⟨h1, h⟩ hFire
          | some _ => rfl
        · left; exact decide_eq_false h1
      simp [sim', HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hbI.simCap,
        hcond]
    have hIdEq : ideal' = ideal := by
      by_cases hid : id < cap κ
      · have hNotN : ((ideal.hcomAnd.hcom.bank i).bits id).isNone = false := by
          rw [← hbI.corruptBits hi id hid]
          cases h : (sim.simHCom.hcom.bank i).bits id with
          | none => exact absurd ⟨by omega, h⟩ hFire
          | some _ => rfl
        simp [ideal', hid, ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
          HCom2State.stepInput, HComState.stepSender, hbI.idealCap, hNotN]
      · simp [ideal', hid]
    rw [hSimEq, hIdEq]; exact hInv

private theorem bankRel_hcomSub_openLin {C : Finset (Fin 2)} {c oc κ : ℕ} {i : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hbI : BankRel C c oc κ i sim ideal)
    (hi : i ∈ C) (ids : List ℕ) (hall : (sim.simHCom.hcom.bank i).allCommitted ids = true) :
    let sim' : ComOTSimState := { sim with simHCom := (sim.simHCom.stepInput i (.openLin ids)).2 }
    let ideal' := if ids.all (· < c) then (ideal.stepInput i (.openLin ids)).2 else ideal
    BankRel C c oc κ i sim' ideal' := by
  intro sim' ideal'
  have hSimB : sim'.simHCom.hcom.bank i = { sim.simHCom.hcom.bank i with
      opened := Function.update (sim.simHCom.hcom.bank i).opened ids
        (some (xorBits (sim.simHCom.hcom.bank i).bits ids)) } := by
    simp [sim', HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hall]
  have hIdAll : ids.all (· < c) = true → (ideal.hcomAnd.hcom.bank i).allCommitted ids = true ∧
      xorBits (ideal.hcomAnd.hcom.bank i).bits ids = xorBits (sim.simHCom.hcom.bank i).bits ids :=
    fun hids => by
      have heq : ∀ j ∈ ids, (ideal.hcomAnd.hcom.bank i).bits j = (sim.simHCom.hcom.bank i).bits j :=
        fun j hj => (hbI.corruptBits hi j (by simpa using (List.all_eq_true.mp hids) j hj)).symm
      have hall' : ∀ j ∈ ids, ((sim.simHCom.hcom.bank i).bits j).isSome = true := by
        simpa [HComState.allCommitted] using hall
      refine ⟨?_, ?_⟩
      · simp only [HComState.allCommitted, List.all_eq_true]
        intro j hj; rw [heq j hj]; exact hall' j hj
      · have hfold : ∀ (l : List ℕ) (init : Bool),
            (∀ j ∈ l, (ideal.hcomAnd.hcom.bank i).bits j = (sim.simHCom.hcom.bank i).bits j) →
            l.foldl (fun acc j => acc ^^ ((ideal.hcomAnd.hcom.bank i).bits j).getD false) init =
            l.foldl (fun acc j => acc ^^ ((sim.simHCom.hcom.bank i).bits j).getD false) init := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons x xs ih =>
            intro init hEq; simp only [List.foldl_cons, hEq x (List.mem_cons_self ..)]
            exact ih _ fun y hy => hEq y (List.mem_cons_of_mem x hy)
        exact hfold ids false heq
  have hIdB : ideal'.hcomAnd.hcom.bank i = if ids.all (· < c) then { ideal.hcomAnd.hcom.bank i with
        opened := Function.update (ideal.hcomAnd.hcom.bank i).opened ids
          (some (xorBits (sim.simHCom.hcom.bank i).bits ids)) }
      else ideal.hcomAnd.hcom.bank i := by
    by_cases hids : ids.all (· < c) = true
    · obtain ⟨hA, hX⟩ := hIdAll hids
      simp [ideal', hids, ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
        HCom2State.stepInput, HComState.stepSender, hA, hX]
    · simp [ideal', hids]
  have hSimA : sim'.simHCom.andSlots = sim.simHCom.andSlots := by
    simp [sim', HComAndState.stepInput]
  have hIdA : ideal'.hcomAnd.andSlots = ideal.hcomAnd.andSlots := by
    by_cases hids : ids.all (· < c) = true <;>
      simp [ideal', hids, ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput]
  refine
    { simCap := by rw [hSimB]; exact hbI.simCap
      idealCap := by rw [hIdB]; split_ifs <;> exact hbI.idealCap
      abortedEq := by rw [hSimB, hIdB]; split_ifs <;> exact hbI.abortedEq
      comDelUser := fun j hj => by rw [hSimB, hIdB]; split_ifs <;> exact hbI.comDelUser j hj
      openDelUser := fun l hl => by rw [hSimB, hIdB]; split_ifs <;> exact hbI.openDelUser l hl
      simBitsLt := fun j hj => by rw [hSimB] at hj; exact hbI.simBitsLt j hj
      idealBitsLt := fun j hj => by rw [hIdB] at hj; split_ifs at hj <;> exact hbI.idealBitsLt j hj
      comDelBits := fun j hj => by rw [hSimB] at hj ⊢; exact hbI.comDelBits j hj
      openDelOpened := fun l hl => by
        rw [hSimB] at hl ⊢; dsimp only at hl ⊢; by_cases hli : l = ids
        · subst hli; simp
        · rw [Function.update_of_ne hli]; exact hbI.openDelOpened l hl
      idealComDelBits := fun j hj => by
        rw [hIdB] at hj ⊢; split_ifs at hj ⊢ <;> exact hbI.idealComDelBits j hj
      idealOpenDelOpened := fun l hl => by
        rw [hIdB] at hl ⊢; split_ifs at hl ⊢ with hids
        · dsimp only at hl ⊢; by_cases hli : l = ids
          · subst hli; simp
          · rw [Function.update_of_ne hli]; exact hbI.idealOpenDelOpened l hl
        · exact hbI.idealOpenDelOpened l hl
      idealOpenedXor := fun l v hv => by
        rw [hIdB] at hv ⊢; split_ifs at hv ⊢ with hids
        · dsimp only at hv ⊢; by_cases hli : l = ids
          · subst hli; simp only [Function.update_self, Option.some.injEq] at hv
            subst hv; exact ⟨(hIdAll hids).1, (hIdAll hids).2.symm⟩
          · rw [Function.update_of_ne hli] at hv; exact hbI.idealOpenedXor l v hv
        · exact hbI.idealOpenedXor l v hv
      corruptBits := fun _ j hj => by rw [hSimB, hIdB]; split_ifs <;> exact hbI.corruptBits hi j hj
      corruptOpened := fun _ l hl => by
        rw [hSimB, hIdB]; by_cases hids : ids.all (· < c) = true
        · simp only [hids, ↓reduceIte]; by_cases hli : l = ids
          · subst hli; simp
          · simp [Function.update_of_ne hli, hbI.corruptOpened hi l hl]
        · have hne : l ≠ ids := fun h => hids (h ▸ hl)
          simp [hids, Function.update_of_ne hne, hbI.corruptOpened hi l hl]
      corruptOpenedXor := fun _ l v hv => by
        rw [hSimB] at hv ⊢; dsimp only at hv ⊢; by_cases hli : l = ids
        · subst hli; simp only [Function.update_self, Option.some.injEq] at hv
          subst hv; exact ⟨hall, rfl⟩
        · rw [Function.update_of_ne hli] at hv; exact hbI.corruptOpenedXor hi l v hv
      corruptAndHolds := fun _ idD idA idB h => by
        rw [hSimA] at h
        simpa only [HComAndState.andHolds, hSimB] using hbI.corruptAndHolds hi idD idA idB h
      corruptAndUser := fun _ idD hidD => by rw [hSimA, hIdA]; exact hbI.corruptAndUser hi idD hidD
      honestBitsSub := fun hNC => absurd hi hNC, honestOpenedSub := fun hNC => absurd hi hNC
      honestAndUser := fun hNC => absurd hi hNC, honestScratchBits := fun hNC => absurd hi hNC }

private theorem goodInv_hcomSub_openLin_fire {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∈ C) (ids : List ℕ)
    (hall : (sim.simHCom.hcom.bank i).allCommitted ids = true) :
    let sim' : ComOTSimState := { sim with simHCom := (sim.simHCom.stepInput i (.openLin ids)).2 }
    let ideal' := if ids.all (· < cap κ) then (ideal.stepInput i (.openLin ids)).2 else ideal
    GoodInv C cap otCap κ sim' ideal' track := by
  intro sim' ideal'
  have hbI := hInv.bankRel i
  have hSimB : sim'.simHCom.hcom.bank i = { sim.simHCom.hcom.bank i with
      opened := Function.update (sim.simHCom.hcom.bank i).opened ids
        (some (xorBits (sim.simHCom.hcom.bank i).bits ids)) } := by
    simp [sim', HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hall]
  have hSimB_ne : ∀ q ≠ i, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q := fun q hq => by
    simp [sim', HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hall,
      Function.update_of_ne hq]
  have hIdB_ne : ∀ q ≠ i, ideal'.hcomAnd.hcom.bank q = ideal.hcomAnd.hcom.bank q := fun q hq => by
    by_cases hids : ids.all (· < cap κ) = true
    · simp only [ideal', hids, ↓reduceIte, ComOTState.stepInput, ComOTState.stepHComAnd,
        HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
      update_simp
    · simp [ideal', hids]
  have hSimBits : ∀ q, (sim'.simHCom.hcom.bank q).bits = (sim.simHCom.hcom.bank q).bits :=
    fun q => by
      by_cases hqi : q = i
      · subst hqi; rw [hSimB]
      · rw [hSimB_ne q hqi]
  have hIdBits : ∀ q, (ideal'.hcomAnd.hcom.bank q).bits = (ideal.hcomAnd.hcom.bank q).bits :=
    fun q => by
      by_cases hqi : q = i
      · subst hqi; by_cases hids : ids.all (· < cap κ) = true
        · simp only [ideal', hids, ↓reduceIte, ComOTState.stepInput, ComOTState.stepHComAnd,
            HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
          split_ifs <;> simp
        · simp [ideal', hids]
      · rw [hIdB_ne q hqi]
  have hOT : ideal'.otSlots = ideal.otSlots := by
    by_cases hids : ids.all (· < cap κ) = true <;>
      simp [ideal', hids, ComOTState.stepInput, ComOTState.stepHComAnd]
  have hOpenMono : ∀ q l v, (sim.simHCom.hcom.bank q).opened l = some v →
      (sim'.simHCom.hcom.bank q).opened l = some v := fun q l v ho => by
    by_cases hqi : q = i
    · subst hqi; rw [hSimB]; dsimp only; by_cases hli : l = ids
      · subst hli; simp [(hbI.corruptOpenedXor hi l v ho).2]
      · rw [Function.update_of_ne hli]; exact ho
    · rw [hSimB_ne q hqi]; exact ho
  have hBR' := bankRel_hcomSub_openLin hbI hi ids hall
  refine
    { otCapEq := by by_cases hids : ids.all (· < cap κ) = true <;>
        simp [ideal', hids, ComOTState.stepInput, ComOTState.stepHComAnd, hInv.otCapEq]
      bankRel := fun q => by
        by_cases hqi : q = i
        · subst hqi; exact hBR'
        · exact (hInv.bankRel q).congr (hSimB_ne q hqi) (hIdB_ne q hqi)
            (by simp [sim', HComAndState.stepInput])
            (by by_cases hids : ids.all (· < cap κ) = true <;> simp [ideal', hids,
              ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput]) rfl rfl
      fotRel :=
        { hInv.fotRel with
          simABitsKnown := fun dir hdir otId hot j hj k hk side β hSome => by
            simpa only [hSimBits] using
              hInv.fotRel.simABitsKnown dir hdir otId hot j hj k hk side β hSome }
      senderSlot := fun s hs ot hot =>
        (hInv.senderSlot s hs ot hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ => rfl)
          (congrFun (congrFun hOT s) ot) rfl (fun j _ => congrFun (hIdBits s) j)
          (fun j _ => congrFun (hIdBits (1 - s)) j) (fun j _ => congrFun (hSimBits (1 - s)) j)
          (fun _ l v _ ho => hOpenMono (1 - s) l v ho)
          (fun hNC l _ => by rw [hSimB_ne (1 - s) (fun h => hNC (h ▸ hi))])
          (fun l _ => by rw [hSimB_ne s (fun h => hs (h ▸ hi))])
          (fun _ _ _ _ h => by simpa [sim', HComAndState.stepInput] using h)
          (fun hC hPast => corruptRecv_uSlot_isSome hInv hs hC hot hPast)
      recvSlot := fun s hr ot hot =>
        (hInv.recvSlot s hr ot hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ _ => rfl)
          (congrFun (congrFun hOT s) ot) rfl (fun j _ => congrFun (hIdBits (1 - s)) j)
          (fun j _ => congrFun (hSimBits s) j) (fun l v _ ho => hOpenMono s l v ho)
          (fun l _ => by rw [hSimB_ne (1 - s) (fun h => hr (h ▸ hi))])
          (fun _ _ hy => by rw [hSimBits] at hy; exact hy)
      corruptSenderIdle := hInv.corruptSenderIdle, corruptRecvIdle := hInv.corruptRecvIdle
      outOfRangeIdle := fun s ot hge => by rw [hOT]; exact hInv.outOfRangeIdle s ot hge }

private theorem goodInv_hcomSub_openLin {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∈ C) (ids : List ℕ) :
    let sim' : ComOTSimState := { sim with simHCom := (sim.simHCom.stepInput i (.openLin ids)).2 }
    let ideal' := if ids.all (· < cap κ) then (ideal.stepInput i (.openLin ids)).2 else ideal
    GoodInv C cap otCap κ sim' ideal' track := by
  intro sim' ideal'
  have hbI := hInv.bankRel i
  by_cases hall : (sim.simHCom.hcom.bank i).allCommitted ids = true
  · exact goodInv_hcomSub_openLin_fire hInv hi ids hall
  · have hSimEq : sim' = sim := by
      simp [sim', HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hall]
    have hIdEq : ideal' = ideal := by
      by_cases hids : ids.all (· < cap κ) = true
      · have hIdA : (ideal.hcomAnd.hcom.bank i).allCommitted ids = false := by
          apply Bool.eq_false_iff.mpr; intro hA; apply hall
          simp only [HComState.allCommitted, List.all_eq_true] at hA ⊢
          intro j hj
          rw [hbI.corruptBits hi j (by simpa using (List.all_eq_true.mp hids) j hj)]
          exact hA j hj
        simp [ideal', hids, ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
          HCom2State.stepInput, HComState.stepSender, hIdA]
      · simp [ideal', hids]
    rw [hSimEq, hIdEq]; exact hInv

private theorem bankRel_hcomSub_proveAnd {C : Finset (Fin 2)} {c oc κ : ℕ} {i : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hbI : BankRel C c oc κ i sim ideal)
    (hi : i ∈ C) {idA idB idD : ℕ} (hIdle : sim.simHCom.andSlots i idD = .idle)
    (hHolds : sim.simHCom.andHolds i idA idB idD = true) :
    let sim' : ComOTSimState :=
      { sim with simHCom := (sim.simHCom.stepInput i (.proveAnd idA idB idD)).2 }
    let ideal' := if idA < c && idB < c && idD < c && sim.simHCom.andSlots i idD == .idle then
        (ideal.stepInput i (.proveAnd idA idB idD)).2 else ideal
    BankRel C c oc κ i sim' ideal' := by
  intro sim' ideal'
  have hSimA : sim'.simHCom.andSlots i = Function.update (sim.simHCom.andSlots i) idD
      (.pending idA idB) := by
    simp [sim', HComAndState.stepInput, hIdle, hHolds, HComAndState.setAnd]
  have hHoldsEq : idA < c → idB < c → idD < c → ideal.hcomAnd.andHolds i idA idB idD = true :=
    fun hA hB hD => by
      unfold HComAndState.andHolds bitsAndHolds at hHolds ⊢
      rw [← hbI.corruptBits hi idA hA, ← hbI.corruptBits hi idB hB, ← hbI.corruptBits hi idD hD]
      exact hHolds
  have hIdIdle : idD < c → ideal.hcomAnd.andSlots i idD = .idle := fun hD => by
    rcases hbI.corruptAndUser hi idD hD with ⟨heq, _⟩ | ⟨hIdI, _⟩
    · rw [← heq, hIdle]
    · exact hIdI
  have hSimHCom : sim'.simHCom.hcom = sim.simHCom.hcom := by
    simp [sim', HComAndState.stepInput, hIdle, hHolds, HComAndState.setAnd]
  have hIdHCom : ideal'.hcomAnd.hcom = ideal.hcomAnd.hcom := by
    by_cases hF : (idA < c && idB < c && idD < c && sim.simHCom.andSlots i idD == .idle) = true
    · simp only [ideal', hF, ↓reduceIte, ComOTState.stepInput, ComOTState.stepHComAnd,
        HComAndState.stepInput]; split_ifs <;> rfl
    · simp [ideal', hF]
  refine hbI.of_andSlots_change hSimHCom hIdHCom rfl rfl (fun _ d' a' b' h => by
    rw [hSimA] at h; by_cases hd' : d' = idD
    · rcases hd'.symm with rfl; simp only [Function.update_self, AndSlotState.pending.injEq,
        reduceCtorEq, or_false] at h; rcases h with ⟨rfl, rfl⟩; exact hHolds
    · rw [Function.update_of_ne hd'] at h; exact hbI.corruptAndHolds hi d' a' b' h)
    (fun _ d' hd' => by
      by_cases heq : d' = idD
      · rcases heq.symm with rfl; rw [hSimA, Function.update_self]; by_cases hAB : idA < c ∧ idB < c
        · left
          have hIdP : ideal'.hcomAnd.andSlots i idD = .pending idA idB := by
            simp [ideal', hAB.1, hAB.2, hd', hIdle, ComOTState.stepInput, ComOTState.stepHComAnd,
              HComAndState.stepInput, hIdIdle hd', hHoldsEq hAB.1 hAB.2 hd', HComAndState.setAnd]
          rw [hIdP]; exact ⟨rfl, fun a' b' h => by rcases h with h | h <;> cases h; exact hAB⟩
        · right
          have hbf : (decide (idA < c) && decide (idB < c) && decide (idD < c) &&
              (sim.simHCom.andSlots i idD == .idle)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp only [ideal', hbf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hIdIdle hd', idA, idB, hAB, Or.inl rfl⟩
      · rw [hSimA, Function.update_of_ne heq]
        have hIdEq : ideal'.hcomAnd.andSlots i d' = ideal.hcomAnd.andSlots i d' := by
          by_cases hF : idA < c ∧ idB < c ∧ idD < c
          · simp [ideal', hF.1, hF.2.1, hF.2.2, hIdle, ComOTState.stepInput, ComOTState.stepHComAnd,
              HComAndState.stepInput, hIdIdle hF.2.2, hHoldsEq hF.1 hF.2.1 hF.2.2,
              HComAndState.setAnd, Function.update_of_ne heq]
          · have hbf : (decide (idA < c) && decide (idB < c) && decide (idD < c) &&
                (sim.simHCom.andSlots i idD == .idle)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
            simp [ideal', hbf]
        rw [hIdEq]; exact hbI.corruptAndUser hi d' hd') (fun hNC => absurd hi hNC)

private theorem goodInv_hcomSub_proveAnd {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∈ C) (idA idB idD : ℕ) :
    let sim' : ComOTSimState :=
      { sim with simHCom := (sim.simHCom.stepInput i (.proveAnd idA idB idD)).2 }
    let ideal' :=
      if idA < cap κ && idB < cap κ && idD < cap κ && sim.simHCom.andSlots i idD == .idle then
        (ideal.stepInput i (.proveAnd idA idB idD)).2 else ideal
    GoodInv C cap otCap κ sim' ideal' track := by
  intro sim' ideal'
  have hbI := hInv.bankRel i
  by_cases hFire : sim.simHCom.andSlots i idD = .idle ∧ sim.simHCom.andHolds i idA idB idD = true
  · obtain ⟨hIdle, hHolds⟩ := hFire
    have hSimHCom : sim'.simHCom.hcom = sim.simHCom.hcom := by
      simp [sim', HComAndState.stepInput, hIdle, hHolds, HComAndState.setAnd]
    have hIdHCom : ideal'.hcomAnd.hcom = ideal.hcomAnd.hcom := by
      by_cases hF : (idA < cap κ && idB < cap κ && idD < cap κ &&
          sim.simHCom.andSlots i idD == .idle) = true
      · simp only [ideal', hF, ↓reduceIte, ComOTState.stepInput, ComOTState.stepHComAnd,
          HComAndState.stepInput]; split_ifs <;> rfl
      · simp [ideal', hF]
    have hSimA_ne : ∀ q ≠ i, sim'.simHCom.andSlots q = sim.simHCom.andSlots q := fun q hq => by
      simp [sim', HComAndState.stepInput, hIdle, hHolds, HComAndState.setAnd,
        Function.update_of_ne hq]
    have hIdA_ne : ∀ q ≠ i, ideal'.hcomAnd.andSlots q = ideal.hcomAnd.andSlots q := fun q hq => by
      by_cases hF : (idA < cap κ && idB < cap κ && idD < cap κ &&
          sim.simHCom.andSlots i idD == .idle) = true
      · simp only [ideal', hF, ↓reduceIte, ComOTState.stepInput, ComOTState.stepHComAnd,
          HComAndState.stepInput, HComAndState.setAnd]
        split_ifs
        · update_simp
        · rfl
      · simp [ideal', hF]
    refine hInv.of_hcomMeta_unchanged rfl rfl rfl rfl rfl rfl rfl
      (by by_cases hF : (idA < cap κ && idB < cap κ && idD < cap κ &&
            sim.simHCom.andSlots i idD == .idle) = true <;>
          simp [ideal', hF, ComOTState.stepInput, ComOTState.stepHComAnd])
      (by by_cases hF : (idA < cap κ && idB < cap κ && idD < cap κ &&
            sim.simHCom.andSlots i idD == .idle) = true <;>
          simp [ideal', hF, ComOTState.stepInput, ComOTState.stepHComAnd])
      (fun q => by rw [hSimHCom]) (fun q => by rw [hSimHCom])
      (fun q => by rw [hIdHCom])
      (fun q d' a' b' hv => by
        by_cases hqi : q = i
        · subst hqi; simp only [sim', HComAndState.stepInput, hIdle, hHolds, decide_true,
            Bool.and_true, ↓reduceIte, HComAndState.setAnd, Function.update_self]
          by_cases hd' : d' = idD
          · rcases hd'.symm with rfl; rw [hIdle] at hv; cases hv
          · rw [Function.update_of_ne hd']; exact hv
        · rw [hSimA_ne q hqi]; exact hv)
      (fun q => by
        by_cases hqi : q = i
        · subst hqi; exact bankRel_hcomSub_proveAnd hbI hi hIdle hHolds
        · exact (hInv.bankRel q).congr (by rw [hSimHCom]) (by rw [hIdHCom]) (hSimA_ne q hqi)
            (hIdA_ne q hqi) rfl rfl)
  · have hSimEq : sim' = sim := by
      have hbf : (sim.simHCom.andSlots i idD = AndSlotState.idle &&
          sim.simHCom.andHolds i idA idB idD) = false := by
        rw [Bool.and_eq_false_iff]; by_cases h1 : sim.simHCom.andSlots i idD = .idle
        · right; exact Bool.eq_false_iff.mpr fun h2 => hFire ⟨h1, h2⟩
        · left; exact decide_eq_false h1
      simp [sim', HComAndState.stepInput, hbf]
    have hIdEq : ideal' = ideal := by
      by_cases hF : idA < cap κ ∧ idB < cap κ ∧ idD < cap κ ∧ sim.simHCom.andSlots i idD = .idle
      · obtain ⟨hA, hB, hD, hIdle⟩ := hF
        have hNotH : ideal.hcomAnd.andHolds i idA idB idD = false := by
          unfold HComAndState.andHolds bitsAndHolds
          rw [← hbI.corruptBits hi idA hA, ← hbI.corruptBits hi idB hB, ← hbI.corruptBits hi idD hD]
          exact Bool.eq_false_iff.mpr fun h => hFire ⟨hIdle, h⟩
        simp [ideal', hA, hB, hD, hIdle, ComOTState.stepInput, ComOTState.stepHComAnd,
          HComAndState.stepInput, hNotH]
      · have hbf : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
            (sim.simHCom.andSlots i idD == .idle)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; tauto
        simp [ideal', hbf]
    rw [hSimEq, hIdEq]; exact hInv

/-! ### Slot-`0` backdoor commands (`deliverCommit`, `deliverOpen`, `abort`, `deliverAnd`,
`abortAnd`) -/

private theorem hcom_deliver_bits_opened (hcom : HComAndState) (p : Fin 2) (cmd : HComBackdoor)
    (hCmd : (∃ id, cmd = .deliverCommit id) ∨ (∃ ids, cmd = .deliverOpen ids)) :
    ((hcom.stepBackdoor (.hcom ⟨p, cmd⟩)).2.hcom.bank p).bits = (hcom.hcom.bank p).bits ∧
    ((hcom.stepBackdoor (.hcom ⟨p, cmd⟩)).2.hcom.bank p).opened = (hcom.hcom.bank p).opened := by
  rcases hCmd with ⟨id, rfl⟩ | ⟨ids, rfl⟩ <;>
    (simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
      Function.update_self]; split_ifs <;> exact ⟨rfl, rfl⟩)

private theorem hcom_deliver_cond_bits_opened (ideal : ComOTState) (p : Fin 2)
    (cmd : HComBackdoor) (cond : Prop) [Decidable cond]
    (hCmd : (∃ id, cmd = .deliverCommit id) ∨ (∃ ids, cmd = .deliverOpen ids)) :
    let ideal' := if cond then (ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, cmd⟩))).2 else ideal
    (ideal'.hcomAnd.hcom.bank p).bits = (ideal.hcomAnd.hcom.bank p).bits ∧
    (ideal'.hcomAnd.hcom.bank p).opened = (ideal.hcomAnd.hcom.bank p).opened := by
  by_cases h : cond
  · simp only [h, ↓reduceIte, ComOTState.stepBackdoor]
    exact hcom_deliver_bits_opened ideal.hcomAnd p cmd hCmd
  · simp [h]

private theorem bankRel_hcomSub_deliverCommit {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hbP : BankRel C c oc κ p sim ideal) (id : ℕ)
    (hSync : id < c → ((sim.simHCom.hcom.bank p).bits id).isSome =
      ((ideal.hcomAnd.hcom.bank p).bits id).isSome) :
    let sim' : ComOTSimState :=
      { sim with simHCom := (sim.simHCom.stepBackdoor (.hcom ⟨p, .deliverCommit id⟩)).2 }
    let ideal' := if id < c then
      (ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, .deliverCommit id⟩))).2 else ideal
    BankRel C c oc κ p sim' ideal' := by
  intro sim' ideal'
  have hFireEq : id < c →
      (!(sim.simHCom.hcom.bank p).aborted && ((sim.simHCom.hcom.bank p).bits id).isSome) =
      (!(ideal.hcomAnd.hcom.bank p).aborted && ((ideal.hcomAnd.hcom.bank p).bits id).isSome) :=
    fun hid => by rw [hbP.abortedEq, hSync hid]
  obtain ⟨hSimBits, hSimOpen⟩ :=
    hcom_deliver_bits_opened sim.simHCom p (.deliverCommit id) (Or.inl ⟨id, rfl⟩)
  obtain ⟨hIdBits, hIdOpen⟩ :=
    hcom_deliver_cond_bits_opened ideal p (.deliverCommit id) (id < c) (Or.inl ⟨id, rfl⟩)
  refine
    { simCap := by
        simp only [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, Function.update_self]; split_ifs <;> exact hbP.simCap
      idealCap := by
        by_cases hid : id < c
        · simp only [ideal', hid, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
            HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_self]
          split_ifs <;> exact hbP.idealCap
        · simp only [ideal', hid, ↓reduceIte]; exact hbP.idealCap
      abortedEq := by
        by_cases hid : id < c
        · simp only [sim', ideal', hid, ↓reduceIte, ComOTState.stepBackdoor,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self]; split_ifs <;> exact hbP.abortedEq
        · simp only [sim', ideal', hid, ↓reduceIte, HComAndState.stepBackdoor,
            HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_self]
          split_ifs <;> exact hbP.abortedEq
      comDelUser := fun j hj => by
        by_cases hid : id < c
        · simp only [sim', ideal', hid, ↓reduceIte, ComOTState.stepBackdoor,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self, hFireEq hid]
          split_ifs
          · by_cases hji : j = id
            · subst hji; simp
            · simp [Function.update_of_ne hji, hbP.comDelUser j hj]
          · exact hbP.comDelUser j hj
        · simp only [sim', ideal', hid, ↓reduceIte, HComAndState.stepBackdoor,
            HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_self]
          split_ifs
          · update_simp using hbP.comDelUser j hj
          · exact hbP.comDelUser j hj
      openDelUser := fun l hl => by
        by_cases hid : id < c
        · simp only [sim', ideal', hid, ↓reduceIte, ComOTState.stepBackdoor,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self]; split_ifs <;> exact hbP.openDelUser l hl
        · simp only [sim', ideal', hid, ↓reduceIte, HComAndState.stepBackdoor,
            HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_self]
          split_ifs <;> exact hbP.openDelUser l hl
      simBitsLt := fun j hj => by rw [hSimBits] at hj; exact hbP.simBitsLt j hj
      idealBitsLt := fun j hj => by rw [hIdBits] at hj; exact hbP.idealBitsLt j hj
      comDelBits := fun j hj => by
        rw [hSimBits]; simp only [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, Function.update_self] at hj
        split_ifs at hj with hf
        · dsimp only at hj; by_cases hji : j = id
          · subst hji; exact (Bool.and_eq_true _ _ |>.mp hf).2
          · rw [Function.update_of_ne hji] at hj; exact hbP.comDelBits j hj
        · exact hbP.comDelBits j hj
      openDelOpened := fun l hl => by
        rw [hSimOpen]; simp only [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, Function.update_self] at hl
        split_ifs at hl <;> exact hbP.openDelOpened l hl
      idealComDelBits := fun j hj => by
        rw [hIdBits]; by_cases hid : id < c
        · simp only [ideal', hid, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
            HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_self] at hj
          split_ifs at hj with hf
          · dsimp only at hj; by_cases hji : j = id
            · subst hji; exact (Bool.and_eq_true _ _ |>.mp hf).2
            · rw [Function.update_of_ne hji] at hj; exact hbP.idealComDelBits j hj
          · exact hbP.idealComDelBits j hj
        · simp only [ideal', hid, ↓reduceIte] at hj; exact hbP.idealComDelBits j hj
      idealOpenDelOpened := fun l hl => by
        rw [hIdOpen]; by_cases hid : id < c
        · simp only [ideal', hid, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
            HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_self] at hl
          split_ifs at hl <;> exact hbP.idealOpenDelOpened l hl
        · simp only [ideal', hid, ↓reduceIte] at hl; exact hbP.idealOpenDelOpened l hl
      idealOpenedXor := fun l v hv => by
        rw [hIdOpen] at hv; rw [HComState.allCommitted, xorBits, hIdBits]
        exact hbP.idealOpenedXor l v hv
      corruptBits := fun hC j hj => by rw [hSimBits, hIdBits]; exact hbP.corruptBits hC j hj
      corruptOpened := fun hC l hl => by rw [hSimOpen, hIdOpen]; exact hbP.corruptOpened hC l hl
      corruptOpenedXor := fun hC l v hv => by
        rw [hSimOpen] at hv; rw [HComState.allCommitted, xorBits, hSimBits]
        exact hbP.corruptOpenedXor hC l v hv
      corruptAndHolds := fun hC d' a' b' h => by
        rw [HComAndState.andHolds, hSimBits]
        exact hbP.corruptAndHolds hC d' a' b' (by simpa [sim', HComAndState.stepBackdoor] using h)
      corruptAndUser := fun hC d' hd' => by
        by_cases hid : id < c <;>
          simpa [sim', ideal', hid, ComOTState.stepBackdoor, HComAndState.stepBackdoor] using
            hbP.corruptAndUser hC d' hd'
      honestBitsSub := fun hNC j hj h => by
        rw [hSimBits] at h; rw [hIdBits]; exact hbP.honestBitsSub hNC j hj h
      honestOpenedSub := fun hNC l v hl hv => by
        rw [hSimOpen] at hv; rw [hIdOpen]; exact hbP.honestOpenedSub hNC l v hl hv
      honestAndUser := fun hNC d' hd' => by
        by_cases hid : id < c <;>
          simpa [sim', ideal', hid, ComOTState.stepBackdoor, HComAndState.stepBackdoor] using
            hbP.honestAndUser hNC d' hd'
      honestScratchBits := fun hNC j hge hlt exp hexp => by
        rw [hSimBits]; exact hbP.honestScratchBits hNC j hge hlt exp hexp }

private theorem goodInv_hcomSub_deliverCommit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (id : ℕ)
    (hSync : id < cap κ → ((sim.simHCom.hcom.bank p).bits id).isSome =
      ((ideal.hcomAnd.hcom.bank p).bits id).isSome) :
    let sim' : ComOTSimState :=
      { sim with simHCom := (sim.simHCom.stepBackdoor (.hcom ⟨p, .deliverCommit id⟩)).2 }
    let ideal' := if id < cap κ then
      (ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, .deliverCommit id⟩))).2 else ideal
    GoodInv C cap otCap κ sim' ideal' track := by
  intro sim' ideal'
  refine hInv.of_hcomMeta_unchanged rfl rfl rfl rfl rfl rfl rfl
    (by by_cases hid : id < cap κ
        · simp [ideal', hid, ComOTState.stepBackdoor]
        · simp [ideal', hid])
    (by by_cases hid : id < cap κ
        · simp [ideal', hid, ComOTState.stepBackdoor]
        · simp [ideal', hid])
    (fun q => by
      by_cases hqp : q = p
      · subst hqp; simp only [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, Function.update_self]; split_ifs <;> rfl
      · simp [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor, Function.update_of_ne hqp])
    (fun q => by
      by_cases hqp : q = p
      · subst hqp; simp only [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, Function.update_self]; split_ifs <;> rfl
      · simp [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor, Function.update_of_ne hqp])
    (fun q => by
      by_cases hid : id < cap κ
      · by_cases hqp : q = p
        · subst hqp; simp only [ideal', hid, ↓reduceIte, ComOTState.stepBackdoor,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self]; split_ifs <;> rfl
        · simp [ideal', hid, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
            HCom2State.stepBackdoor, Function.update_of_ne hqp]
      · simp [ideal', hid])
    (fun _ _ _ _ hv => by simpa [sim', HComAndState.stepBackdoor] using hv)
    (fun q => by
      by_cases hqp : q = p
      · subst hqp; exact bankRel_hcomSub_deliverCommit (hInv.bankRel q) id hSync
      · exact (hInv.bankRel q).congr
          (by simp [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
            Function.update_of_ne hqp])
          (by by_cases hid : id < cap κ <;> simp [ideal', hid, ComOTState.stepBackdoor,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, Function.update_of_ne hqp])
          (by simp [sim', HComAndState.stepBackdoor])
          (by by_cases hid : id < cap κ <;> simp [ideal', hid, ComOTState.stepBackdoor,
            HComAndState.stepBackdoor]) rfl rfl)

private theorem bankRel_hcomSub_deliverOpen {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hbP : BankRel C c oc κ p sim ideal) (ids : List ℕ)
    (hSync : ids.all (· < c) = true → ((sim.simHCom.hcom.bank p).opened ids).isSome =
      ((ideal.hcomAnd.hcom.bank p).opened ids).isSome) :
    let sim' : ComOTSimState :=
      { sim with simHCom := (sim.simHCom.stepBackdoor (.hcom ⟨p, .deliverOpen ids⟩)).2 }
    let ideal' := if ids.all (· < c) then
      (ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, .deliverOpen ids⟩))).2 else ideal
    BankRel C c oc κ p sim' ideal' := by
  intro sim' ideal'
  have hFireEq : ids.all (· < c) = true →
      (!(sim.simHCom.hcom.bank p).aborted && ((sim.simHCom.hcom.bank p).opened ids).isSome) =
      (!(ideal.hcomAnd.hcom.bank p).aborted && ((ideal.hcomAnd.hcom.bank p).opened ids).isSome) :=
    fun hids => by rw [hbP.abortedEq, hSync hids]
  obtain ⟨hSimBits, hSimOpen⟩ :=
    hcom_deliver_bits_opened sim.simHCom p (.deliverOpen ids) (Or.inr ⟨ids, rfl⟩)
  obtain ⟨hIdBits, hIdOpen⟩ :=
    hcom_deliver_cond_bits_opened ideal p (.deliverOpen ids) (ids.all (· < c) = true)
      (Or.inr ⟨ids, rfl⟩)
  refine
    { simCap := by
        simp only [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, Function.update_self]; split_ifs <;> exact hbP.simCap
      idealCap := by
        by_cases hids : ids.all (· < c) = true
        · simp only [ideal', hids, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
            HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_self]
          split_ifs <;> exact hbP.idealCap
        · simp only [ideal', hids, Bool.false_eq_true, ↓reduceIte]; exact hbP.idealCap
      abortedEq := by
        by_cases hids : ids.all (· < c) = true
        · simp only [sim', ideal', hids, ↓reduceIte, ComOTState.stepBackdoor,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self]; split_ifs <;> exact hbP.abortedEq
        · simp only [sim', ideal', hids, Bool.false_eq_true, ↓reduceIte,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self]; split_ifs <;> exact hbP.abortedEq
      comDelUser := fun j hj => by
        by_cases hids : ids.all (· < c) = true
        · simp only [sim', ideal', hids, ↓reduceIte, ComOTState.stepBackdoor,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self]; split_ifs <;> exact hbP.comDelUser j hj
        · simp only [sim', ideal', hids, Bool.false_eq_true, ↓reduceIte,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self]; split_ifs <;> exact hbP.comDelUser j hj
      openDelUser := fun l hl => by
        by_cases hids : ids.all (· < c) = true
        · simp only [sim', ideal', hids, ↓reduceIte, ComOTState.stepBackdoor,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self, hFireEq hids]
          split_ifs
          · by_cases hli : l = ids
            · subst hli; simp
            · simp [Function.update_of_ne hli, hbP.openDelUser l hl]
          · exact hbP.openDelUser l hl
        · simp only [sim', ideal', hids, Bool.false_eq_true, ↓reduceIte,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self]
          split_ifs
          · have hne : l ≠ ids := fun h => hids (h ▸ hl)
            simp [Function.update_of_ne hne, hbP.openDelUser l hl]
          · exact hbP.openDelUser l hl
      simBitsLt := fun j hj => by rw [hSimBits] at hj; exact hbP.simBitsLt j hj
      idealBitsLt := fun j hj => by rw [hIdBits] at hj; exact hbP.idealBitsLt j hj
      comDelBits := fun j hj => by
        rw [hSimBits]; simp only [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, Function.update_self] at hj
        split_ifs at hj <;> exact hbP.comDelBits j hj
      openDelOpened := fun l hl => by
        rw [hSimOpen]; simp only [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, Function.update_self] at hl
        split_ifs at hl with hf
        · dsimp only at hl; by_cases hli : l = ids
          · subst hli; exact (Bool.and_eq_true _ _ |>.mp hf).2
          · rw [Function.update_of_ne hli] at hl; exact hbP.openDelOpened l hl
        · exact hbP.openDelOpened l hl
      idealComDelBits := fun j hj => by
        rw [hIdBits]; by_cases hids : ids.all (· < c) = true
        · simp only [ideal', hids, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
            HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_self] at hj
          split_ifs at hj <;> exact hbP.idealComDelBits j hj
        · simp only [ideal', hids, Bool.false_eq_true, ↓reduceIte] at hj
          exact hbP.idealComDelBits j hj
      idealOpenDelOpened := fun l hl => by
        rw [hIdOpen]; by_cases hids : ids.all (· < c) = true
        · simp only [ideal', hids, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
            HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_self] at hl
          split_ifs at hl with hf
          · dsimp only at hl; by_cases hli : l = ids
            · subst hli; exact (Bool.and_eq_true _ _ |>.mp hf).2
            · rw [Function.update_of_ne hli] at hl; exact hbP.idealOpenDelOpened l hl
          · exact hbP.idealOpenDelOpened l hl
        · simp only [ideal', hids, Bool.false_eq_true, ↓reduceIte] at hl
          exact hbP.idealOpenDelOpened l hl
      idealOpenedXor := fun l v hv => by
        rw [hIdOpen] at hv; rw [HComState.allCommitted, xorBits, hIdBits]
        exact hbP.idealOpenedXor l v hv
      corruptBits := fun hC j hj => by rw [hSimBits, hIdBits]; exact hbP.corruptBits hC j hj
      corruptOpened := fun hC l hl => by rw [hSimOpen, hIdOpen]; exact hbP.corruptOpened hC l hl
      corruptOpenedXor := fun hC l v hv => by
        rw [hSimOpen] at hv; rw [HComState.allCommitted, xorBits, hSimBits]
        exact hbP.corruptOpenedXor hC l v hv
      corruptAndHolds := fun hC d' a' b' h => by
        rw [HComAndState.andHolds, hSimBits]
        exact hbP.corruptAndHolds hC d' a' b' (by simpa [sim', HComAndState.stepBackdoor] using h)
      corruptAndUser := fun hC d' hd' => by
        by_cases hids : ids.all (· < c) = true <;>
          simpa [sim', ideal', hids, ComOTState.stepBackdoor, HComAndState.stepBackdoor] using
            hbP.corruptAndUser hC d' hd'
      honestBitsSub := fun hNC j hj h => by
        rw [hSimBits] at h; rw [hIdBits]; exact hbP.honestBitsSub hNC j hj h
      honestOpenedSub := fun hNC l v hl hv => by
        rw [hSimOpen] at hv; rw [hIdOpen]; exact hbP.honestOpenedSub hNC l v hl hv
      honestAndUser := fun hNC d' hd' => by
        by_cases hids : ids.all (· < c) = true <;>
          simpa [sim', ideal', hids, ComOTState.stepBackdoor, HComAndState.stepBackdoor] using
            hbP.honestAndUser hNC d' hd'
      honestScratchBits := fun hNC j hge hlt exp hexp => by
        rw [hSimBits]; exact hbP.honestScratchBits hNC j hge hlt exp hexp }

private theorem goodInv_hcomSub_deliverOpen {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (ids : List ℕ)
    (hSync : ids.all (· < cap κ) = true → ((sim.simHCom.hcom.bank p).opened ids).isSome =
      ((ideal.hcomAnd.hcom.bank p).opened ids).isSome) :
    let sim' : ComOTSimState :=
      { sim with simHCom := (sim.simHCom.stepBackdoor (.hcom ⟨p, .deliverOpen ids⟩)).2 }
    let ideal' := if ids.all (· < cap κ) then
      (ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, .deliverOpen ids⟩))).2 else ideal
    GoodInv C cap otCap κ sim' ideal' track := by
  intro sim' ideal'
  refine hInv.of_hcomMeta_unchanged rfl rfl rfl rfl rfl rfl rfl
    (by by_cases hids : ids.all (· < cap κ) = true
        · simp [ideal', hids, ComOTState.stepBackdoor]
        · simp [ideal', hids])
    (by by_cases hids : ids.all (· < cap κ) = true
        · simp [ideal', hids, ComOTState.stepBackdoor]
        · simp [ideal', hids])
    (fun q => by
      by_cases hqp : q = p
      · subst hqp; simp only [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, Function.update_self]; split_ifs <;> rfl
      · simp [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor, Function.update_of_ne hqp])
    (fun q => by
      by_cases hqp : q = p
      · subst hqp; simp only [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, Function.update_self]; split_ifs <;> rfl
      · simp [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor, Function.update_of_ne hqp])
    (fun q => by
      by_cases hids : ids.all (· < cap κ) = true
      · by_cases hqp : q = p
        · subst hqp; simp only [ideal', hids, ↓reduceIte, ComOTState.stepBackdoor,
            HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self]; split_ifs <;> rfl
        · simp [ideal', hids, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
            HCom2State.stepBackdoor, Function.update_of_ne hqp]
      · simp [ideal', hids])
    (fun _ _ _ _ hv => by simpa [sim', HComAndState.stepBackdoor] using hv)
    (fun q => by
      by_cases hqp : q = p
      · subst hqp; exact bankRel_hcomSub_deliverOpen (hInv.bankRel q) ids hSync
      · exact (hInv.bankRel q).congr
          (by simp [sim', HComAndState.stepBackdoor, HCom2State.stepBackdoor,
            Function.update_of_ne hqp])
          (by by_cases hids : ids.all (· < cap κ) = true <;> simp [ideal', hids,
            ComOTState.stepBackdoor, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
            Function.update_of_ne hqp])
          (by simp [sim', HComAndState.stepBackdoor])
          (by by_cases hids : ids.all (· < cap κ) = true <;> simp [ideal', hids,
            ComOTState.stepBackdoor, HComAndState.stepBackdoor]) rfl rfl)

private theorem goodInv_hcomSub_abort {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) :
    GoodInv C cap otCap κ
      { sim with simHCom := (sim.simHCom.stepBackdoor (.hcom ⟨p, .abort⟩)).2 }
      (ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, .abort⟩))).2 track := by
  have hSimB : ((sim.simHCom.stepBackdoor (.hcom ⟨p, .abort⟩)).2.hcom.bank p) =
      { sim.simHCom.hcom.bank p with aborted := true } := by
    simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  have hIdB : ((ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, .abort⟩))).2.hcomAnd.hcom.bank p) =
      { ideal.hcomAnd.hcom.bank p with aborted := true } := by
    simp [ComOTState.stepBackdoor, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
      HComState.stepBackdoor]
  have hSimBits : ∀ q, ((sim.simHCom.stepBackdoor (.hcom ⟨p, .abort⟩)).2.hcom.bank q).bits =
      (sim.simHCom.hcom.bank q).bits := fun q => by
    by_cases hqp : q = p <;> simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor,
      HComState.stepBackdoor, hqp]
  refine hInv.of_hcomMeta_unchanged rfl rfl rfl rfl rfl rfl rfl rfl rfl hSimBits
    (fun q => by by_cases hqp : q = p <;> simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor,
      HComState.stepBackdoor, hqp])
    (fun q => by by_cases hqp : q = p <;> simp [ComOTState.stepBackdoor, HComAndState.stepBackdoor,
      HCom2State.stepBackdoor, HComState.stepBackdoor, hqp])
    (fun _ _ _ _ hv => hv) (fun q => by
      by_cases hqp : q = p
      · subst hqp; have hb := hInv.bankRel q
        exact
          { simCap := by rw [hSimB]; exact hb.simCap
            idealCap := by rw [hIdB]; exact hb.idealCap
            abortedEq := by rw [hSimB, hIdB]
            comDelUser := fun j hj => by rw [hSimB, hIdB]; exact hb.comDelUser j hj
            openDelUser := fun l hl => by rw [hSimB, hIdB]; exact hb.openDelUser l hl
            simBitsLt := fun j hj => by rw [hSimB] at hj; exact hb.simBitsLt j hj
            idealBitsLt := fun j hj => by rw [hIdB] at hj; exact hb.idealBitsLt j hj
            comDelBits := fun j hj => by rw [hSimB] at hj ⊢; exact hb.comDelBits j hj
            openDelOpened := fun l hl => by rw [hSimB] at hl ⊢; exact hb.openDelOpened l hl
            idealComDelBits := fun j hj => by rw [hIdB] at hj ⊢; exact hb.idealComDelBits j hj
            idealOpenDelOpened := fun l hl => by
              rw [hIdB] at hl ⊢; exact hb.idealOpenDelOpened l hl
            idealOpenedXor := fun l v hv => by rw [hIdB] at hv ⊢; exact hb.idealOpenedXor l v hv
            corruptBits := fun hC j hj => by rw [hSimB, hIdB]; exact hb.corruptBits hC j hj
            corruptOpened := fun hC l hl => by rw [hSimB, hIdB]; exact hb.corruptOpened hC l hl
            corruptOpenedXor := fun hC l v hv => by
              rw [hSimB] at hv ⊢; exact hb.corruptOpenedXor hC l v hv
            corruptAndHolds := fun hC d' a' b' h => by
              simpa only [HComAndState.andHolds, hSimBits q] using hb.corruptAndHolds hC d' a' b' h
            corruptAndUser := hb.corruptAndUser
            honestBitsSub := fun hNC j hj h => by
              rw [hSimB] at h; rw [hIdB]; exact hb.honestBitsSub hNC j hj h
            honestOpenedSub := fun hNC l v hl hv => by
              rw [hSimB] at hv; rw [hIdB]; exact hb.honestOpenedSub hNC l v hl hv
            honestAndUser := hb.honestAndUser
            honestScratchBits := fun hNC j hge hlt exp hexp => by
              rw [hSimB]; exact hb.honestScratchBits hNC j hge hlt exp hexp }
      · exact (hInv.bankRel q).congr
          (by simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, Function.update_of_ne hqp])
          (by simp [ComOTState.stepBackdoor, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
            Function.update_of_ne hqp]) rfl rfl rfl rfl)

private theorem bankRel_hcomSub_deliverAnd {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hbP : BankRel C c oc κ p sim ideal) (idD : ℕ)
    (hSync : p ∉ C → idD < c → sim.simHCom.andSlots p idD = ideal.hcomAnd.andSlots p idD) :
    let sim' : ComOTSimState :=
      { sim with simHCom := (sim.simHCom.stepBackdoor (.deliverAnd p idD)).2 }
    let ideal' := if idD < c then (ideal.stepBackdoor (.hcomAnd (.deliverAnd p idD))).2 else ideal
    BankRel C c oc κ p sim' ideal' := by
  intro sim' ideal'
  have hSimHCom : sim'.simHCom.hcom = sim.simHCom.hcom := by
    simp only [sim', HComAndState.stepBackdoor]; split_ifs
    · cases sim.simHCom.andSlots p idD <;> rfl
    · rfl
  have hIdHCom : ideal'.hcomAnd.hcom = ideal.hcomAnd.hcom := by
    by_cases hlt : idD < c
    · simp only [ideal', hlt, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor]
      split_ifs
      · cases ideal.hcomAnd.andSlots p idD <;> rfl
      · rfl
    · simp [ideal', hlt]
  have hSimA_other : ∀ d' ≠ idD, sim'.simHCom.andSlots p d' = sim.simHCom.andSlots p d' :=
    fun d' hd' => by
      simp only [sim', HComAndState.stepBackdoor]; split_ifs
      · cases sim.simHCom.andSlots p idD <;> simp [HComAndState.setAnd, Function.update_of_ne hd']
      · rfl
  have hIdA_other : ∀ d' ≠ idD, ideal'.hcomAnd.andSlots p d' = ideal.hcomAnd.andSlots p d' :=
    fun d' hd' => by
      by_cases hlt : idD < c
      · simp only [ideal', hlt, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor]
        split_ifs
        · cases ideal.hcomAnd.andSlots p idD <;>
            simp [HComAndState.setAnd, Function.update_of_ne hd']
        · rfl
      · simp [ideal', hlt]
  refine hbP.of_andSlots_change hSimHCom hIdHCom rfl rfl (fun hC d' a' b' h => by
    by_cases hd' : d' = idD
    · rcases hd'.symm with rfl; simp only [sim', HComAndState.stepBackdoor] at h; split_ifs at h
      · cases h0 : sim.simHCom.andSlots p idD with
        | pending a0 b0 =>
          simp only [h0, HComAndState.setAnd, Function.update_self, reduceCtorEq,
            AndSlotState.verified.injEq, false_or] at h
          rcases h with ⟨rfl, rfl⟩; exact hbP.corruptAndHolds hC idD a0 b0 (Or.inl h0)
        | _ => simp only [h0] at h; exact hbP.corruptAndHolds hC idD a' b' (by rwa [h0])
      · exact hbP.corruptAndHolds hC idD a' b' h
    · rw [hSimA_other d' hd'] at h; exact hbP.corruptAndHolds hC d' a' b' h)
    (fun hC d' hd' => by
      by_cases heq : d' = idD
      · rcases heq.symm with rfl
        rcases hbP.corruptAndUser hC idD hd' with ⟨hEq, hAB⟩ | ⟨hIdI, a, b, hN, hPV⟩
        · left; simp only [sim', ideal', hd', ↓reduceIte, ComOTState.stepBackdoor,
            HComAndState.stepBackdoor, hbP.abortedEq, hEq]; split_ifs
          · cases h0 : ideal.hcomAnd.andSlots p idD with
            | pending a0 b0 =>
              simp only [HComAndState.setAnd, Function.update_self, true_and]
              intro a' b' h; rcases h with h | h <;> cases h
              exact hAB a0 b0 (Or.inl (hEq.trans h0))
            | _ => exact ⟨hEq, fun a' b' h => hAB a' b' h⟩
          · exact ⟨hEq, fun a' b' h => hAB a' b' h⟩
        · right
          have hIdS : ideal'.hcomAnd.andSlots p idD = .idle := by
            simp only [ideal', hd', ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor]
            split_ifs <;> simp [hIdI]
          rw [hIdS]; refine ⟨rfl, a, b, hN, ?_⟩
          simp only [sim', HComAndState.stepBackdoor]; split_ifs
          · rcases hPV with hP | hV
            · rw [hP]; exact Or.inr (by simp [HComAndState.setAnd])
            · rw [hV]; exact Or.inr hV
          · exact hPV
      · rw [hSimA_other d' heq, hIdA_other d' heq]; exact hbP.corruptAndUser hC d' hd')
    (fun hNC d' hd' => by
      by_cases heq : d' = idD
      · rcases heq.symm with rfl; have hEq := hSync hNC hd'
        simp only [sim', ideal', hd', ↓reduceIte, ComOTState.stepBackdoor,
          HComAndState.stepBackdoor, hbP.abortedEq, hEq]; split_ifs
        · cases h0 : ideal.hcomAnd.andSlots p idD <;> simp [HComAndState.setAnd, hEq, h0]
        · simp [hEq]
      · rw [hSimA_other d' heq, hIdA_other d' heq]; exact hbP.honestAndUser hNC d' hd')

private theorem goodInv_hcomSub_deliverAnd {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (idD : ℕ)
    (hSync : p ∉ C → idD < cap κ → sim.simHCom.andSlots p idD = ideal.hcomAnd.andSlots p idD) :
    let sim' : ComOTSimState :=
      { sim with simHCom := (sim.simHCom.stepBackdoor (.deliverAnd p idD)).2 }
    let ideal' :=
      if idD < cap κ then (ideal.stepBackdoor (.hcomAnd (.deliverAnd p idD))).2 else ideal
    GoodInv C cap otCap κ sim' ideal' track := by
  intro sim' ideal'
  have hSimHCom : sim'.simHCom.hcom = sim.simHCom.hcom := by
    simp only [sim', HComAndState.stepBackdoor]; split_ifs
    · cases sim.simHCom.andSlots p idD <;> rfl
    · rfl
  have hIdHCom : ideal'.hcomAnd.hcom = ideal.hcomAnd.hcom := by
    by_cases hlt : idD < cap κ
    · simp only [ideal', hlt, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor]
      split_ifs
      · cases ideal.hcomAnd.andSlots p idD <;> rfl
      · rfl
    · simp [ideal', hlt]
  have hSimA_ne : ∀ q ≠ p, sim'.simHCom.andSlots q = sim.simHCom.andSlots q := fun q hq => by
    simp only [sim', HComAndState.stepBackdoor]; split_ifs
    · cases sim.simHCom.andSlots p idD <;> simp [HComAndState.setAnd, Function.update_of_ne hq]
    · rfl
  have hIdA_ne : ∀ q ≠ p, ideal'.hcomAnd.andSlots q = ideal.hcomAnd.andSlots q := fun q hq => by
    by_cases hlt : idD < cap κ
    · simp only [ideal', hlt, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor]
      split_ifs
      · cases ideal.hcomAnd.andSlots p idD <;> simp [HComAndState.setAnd, Function.update_of_ne hq]
      · rfl
    · simp [ideal', hlt]
  refine hInv.of_hcomMeta_unchanged rfl rfl rfl rfl rfl rfl rfl
    (by by_cases hlt : idD < cap κ
        · simp [ideal', hlt, ComOTState.stepBackdoor]
        · simp [ideal', hlt])
    (by by_cases hlt : idD < cap κ
        · simp [ideal', hlt, ComOTState.stepBackdoor]
        · simp [ideal', hlt])
    (fun q => by rw [hSimHCom]) (fun q => by rw [hSimHCom])
    (fun q => by rw [hIdHCom])
    (fun q d' a' b' hv => by
      by_cases hqp : q = p
      · subst hqp; by_cases hd' : d' = idD
        · rcases hd'.symm with rfl
          simp only [sim', HComAndState.stepBackdoor]; split_ifs <;> simp [hv]
        · simp only [sim', HComAndState.stepBackdoor]; split_ifs
          · cases sim.simHCom.andSlots q idD <;>
              simp [HComAndState.setAnd, Function.update_of_ne hd', hv]
          · exact hv
      · rw [hSimA_ne q hqp]; exact hv)
    (fun q => by
      by_cases hqp : q = p
      · subst hqp; exact bankRel_hcomSub_deliverAnd (hInv.bankRel q) idD hSync
      · exact (hInv.bankRel q).congr (by rw [hSimHCom]) (by rw [hIdHCom]) (hSimA_ne q hqp)
          (hIdA_ne q hqp) rfl rfl)

private theorem bankRel_hcomSub_abortAnd {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hbP : BankRel C c oc κ p sim ideal) (idD : ℕ)
    (hSync : p ∉ C → idD < c → sim.simHCom.andSlots p idD = ideal.hcomAnd.andSlots p idD) :
    let wasV := match sim.simHCom.andSlots p idD with | .verified _ _ => true | _ => false
    let sim' : ComOTSimState :=
      { sim with simHCom := (sim.simHCom.stepBackdoor (.abortAnd p idD)).2 }
    let ideal' := if idD < c && !wasV then
      (ideal.stepBackdoor (.hcomAnd (.abortAnd p idD))).2 else ideal
    BankRel C c oc κ p sim' ideal' := by
  intro wasV sim' ideal'
  have hSimHCom : sim'.simHCom.hcom = sim.simHCom.hcom := by
    simp only [sim', HComAndState.stepBackdoor]; cases sim.simHCom.andSlots p idD <;> rfl
  have hIdHCom : ideal'.hcomAnd.hcom = ideal.hcomAnd.hcom := by
    by_cases hF : (idD < c && !wasV) = true
    · simp only [ideal', hF, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor]
      split_ifs
      · cases ideal.hcomAnd.andSlots p idD <;> rfl
      · rfl
    · simp [ideal', hF]
  have hSimA_other : ∀ d' ≠ idD, sim'.simHCom.andSlots p d' = sim.simHCom.andSlots p d' :=
    fun d' hd' => by
      simp only [sim', HComAndState.stepBackdoor]
      cases sim.simHCom.andSlots p idD <;> simp [HComAndState.setAnd, Function.update_of_ne hd']
  have hIdA_other : ∀ d' ≠ idD, ideal'.hcomAnd.andSlots p d' = ideal.hcomAnd.andSlots p d' :=
    fun d' hd' => by
      by_cases hF : (idD < c && !wasV) = true
      · simp only [ideal', hF, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor]
        split_ifs
        · cases ideal.hcomAnd.andSlots p idD <;>
            simp [HComAndState.setAnd, Function.update_of_ne hd']
        · rfl
      · simp [ideal', hF]
  refine hbP.of_andSlots_change hSimHCom hIdHCom rfl rfl (fun hC d' a' b' h => by
    by_cases hd' : d' = idD
    · rcases hd'.symm with rfl; simp only [sim', HComAndState.stepBackdoor] at h
      cases h0 : sim.simHCom.andSlots p idD with
      | verified a0 b0 =>
        simp only [h0, reduceCtorEq, AndSlotState.verified.injEq, false_or] at h
        rcases h with ⟨rfl, rfl⟩; exact hbP.corruptAndHolds hC idD a0 b0 (Or.inr h0)
      | _ => simp [h0, HComAndState.setAnd] at h
    · rw [hSimA_other d' hd'] at h; exact hbP.corruptAndHolds hC d' a' b' h)
    (fun hC d' hd' => by
      by_cases heq : d' = idD
      · rcases heq.symm with rfl
        rcases hbP.corruptAndUser hC idD hd' with ⟨hEq, hAB⟩ | ⟨hIdI, a, b, hN, hPV⟩
        · left; cases h0 : sim.simHCom.andSlots p idD with
          | verified a0 b0 =>
            have hw : wasV = true := by simp [wasV, h0]
            simp only [sim', ideal', hw, Bool.not_true, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, HComAndState.stepBackdoor, h0]
            exact ⟨h0.symm.trans hEq, fun a' b' h => hAB a' b' (by rwa [h0])⟩
          | _ =>
            have hw : wasV = false := by simp [wasV, h0]
            have hId0 : ideal.hcomAnd.andSlots p idD = sim.simHCom.andSlots p idD := hEq.symm
            simp [sim', ideal', hd', hw, ComOTState.stepBackdoor, hbP.idealCap,
              HComAndState.stepBackdoor, hId0, h0, HComAndState.setAnd]
        · rcases hPV with hP | hV
          · left; have hw : wasV = false := by simp [wasV, hP]
            simp [sim', ideal', hd', hw, ComOTState.stepBackdoor, hbP.idealCap,
              HComAndState.stepBackdoor, hP, hIdI, HComAndState.setAnd]
          · right; have hw : wasV = true := by simp [wasV, hV]
            simp only [sim', ideal', hw, Bool.not_true, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, HComAndState.stepBackdoor, hV]
            exact ⟨hIdI, a, b, hN, Or.inr rfl⟩
      · rw [hSimA_other d' heq, hIdA_other d' heq]; exact hbP.corruptAndUser hC d' hd')
    (fun hNC d' hd' => by
      by_cases heq : d' = idD
      · rcases heq.symm with rfl; have hEq := hSync hNC hd'
        cases h0 : sim.simHCom.andSlots p idD with
        | verified a0 b0 =>
          have hw : wasV = true := by simp [wasV, h0]
          have hIdV : ideal.hcomAnd.andSlots p idD = .verified a0 b0 := by rw [← hEq, h0]
          simp [sim', ideal', hw, HComAndState.stepBackdoor, h0, hIdV]
        | _ =>
          have hw : wasV = false := by simp [wasV, h0]
          have hId0 : ideal.hcomAnd.andSlots p idD = sim.simHCom.andSlots p idD := hEq.symm
          simp [sim', ideal', hd', hw, ComOTState.stepBackdoor, hbP.idealCap,
            HComAndState.stepBackdoor, hId0, h0, HComAndState.setAnd]
      · rw [hSimA_other d' heq, hIdA_other d' heq]; exact hbP.honestAndUser hNC d' hd')

private theorem goodInv_hcomSub_abortAnd {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (idD : ℕ)
    (hSync : p ∉ C → idD < cap κ → sim.simHCom.andSlots p idD = ideal.hcomAnd.andSlots p idD) :
    let wasV := match sim.simHCom.andSlots p idD with | .verified _ _ => true | _ => false
    let sim' : ComOTSimState :=
      { sim with simHCom := (sim.simHCom.stepBackdoor (.abortAnd p idD)).2 }
    let ideal' := if idD < cap κ && !wasV then
      (ideal.stepBackdoor (.hcomAnd (.abortAnd p idD))).2 else ideal
    GoodInv C cap otCap κ sim' ideal' track := by
  intro wasV sim' ideal'
  have hSimHCom : sim'.simHCom.hcom = sim.simHCom.hcom := by
    simp only [sim', HComAndState.stepBackdoor]; cases sim.simHCom.andSlots p idD <;> rfl
  have hIdHCom : ideal'.hcomAnd.hcom = ideal.hcomAnd.hcom := by
    by_cases hF : (idD < cap κ && !wasV) = true
    · simp only [ideal', hF, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor]
      split_ifs
      · cases ideal.hcomAnd.andSlots p idD <;> rfl
      · rfl
    · simp [ideal', hF]
  have hSimA_ne : ∀ q ≠ p, sim'.simHCom.andSlots q = sim.simHCom.andSlots q := fun q hq => by
    simp only [sim', HComAndState.stepBackdoor]
    cases sim.simHCom.andSlots p idD <;> simp [HComAndState.setAnd, Function.update_of_ne hq]
  have hIdA_ne : ∀ q ≠ p, ideal'.hcomAnd.andSlots q = ideal.hcomAnd.andSlots q := fun q hq => by
    by_cases hF : (idD < cap κ && !wasV) = true
    · simp only [ideal', hF, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor]
      split_ifs
      · cases ideal.hcomAnd.andSlots p idD <;> simp [HComAndState.setAnd, Function.update_of_ne hq]
      · rfl
    · simp [ideal', hF]
  refine hInv.of_hcomMeta_unchanged rfl rfl rfl rfl rfl rfl rfl
    (by by_cases hF : (idD < cap κ && !wasV) = true
        · simp only [ideal', hF, ↓reduceIte, ComOTState.stepBackdoor]; split_ifs <;> rfl
        · simp [ideal', hF])
    (by by_cases hF : (idD < cap κ && !wasV) = true
        · simp only [ideal', hF, ↓reduceIte, ComOTState.stepBackdoor]; split_ifs <;> rfl
        · simp [ideal', hF])
    (fun q => by rw [hSimHCom]) (fun q => by rw [hSimHCom])
    (fun q => by rw [hIdHCom])
    (fun q d' a' b' hv => by
      by_cases hqp : q = p
      · subst hqp; by_cases hd' : d' = idD
        · rcases hd'.symm with rfl; simp [sim', HComAndState.stepBackdoor, hv]
        · simp only [sim', HComAndState.stepBackdoor]
          cases sim.simHCom.andSlots q idD <;>
            simp [HComAndState.setAnd, Function.update_of_ne hd', hv]
      · rw [hSimA_ne q hqp]; exact hv)
    (fun q => by
      by_cases hqp : q = p
      · subst hqp; exact bankRel_hcomSub_abortAnd (hInv.bankRel q) idD hSync
      · exact (hInv.bankRel q).congr (by rw [hSimHCom]) (by rw [hIdHCom]) (hSimA_ne q hqp)
          (hIdA_ne q hqp) rfl rfl)

/-! ### Combined slot-`0` subroutine handler preservation -/

private theorem runWith_simHandleHComSub_input {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (i : Fin 2) (cmd : HComAndInput) :
    ∀ x ∈ (ProbOracleComp.runWith (idealPureOracle C)
        (simHandleHComSub C (cap κ) (.inl (i, cmd)) sim) ideal).support,
      GoodInv C cap otCap κ x.fst.snd x.snd track := by
  rintro ⟨⟨_, sim'⟩, ideal'⟩ hx
  by_cases hi : i ∈ C
  · cases cmd with
    | commit id b =>
      simp only [simHandleHComSub, hi, not_true_eq_false, ↓reduceIte] at hx
      by_cases hid : id < cap κ
      · simp only [hid, ↓reduceIte, ProbOracleComp.runWith_bind] at hx
        erw [ProbOracleComp.runWith_query] at hx
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inl, hi, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simpa only [hid, ↓reduceIte] using goodInv_hcomSub_commit hInv hi id b
      · simp only [hid, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
          PMF.pure_bind, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simpa only [hid, ↓reduceIte] using goodInv_hcomSub_commit hInv hi id b
    | openLin ids =>
      simp only [simHandleHComSub, hi, not_true_eq_false, ↓reduceIte] at hx
      by_cases hids : ids.all (· < cap κ) = true
      · simp only [hids, ↓reduceIte, ProbOracleComp.runWith_bind] at hx
        erw [ProbOracleComp.runWith_query] at hx
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inl, hi, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simpa only [hids, ↓reduceIte] using goodInv_hcomSub_openLin hInv hi ids
      · simp only [hids, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simpa only [hids, Bool.false_eq_true, ↓reduceIte] using goodInv_hcomSub_openLin hInv hi ids
    | proveAnd idA idB idD =>
      simp only [simHandleHComSub, hi, not_true_eq_false, ↓reduceIte] at hx
      by_cases hF : (idA < cap κ && idB < cap κ && idD < cap κ &&
          sim.simHCom.andSlots i idD == .idle) = true
      · simp only [hF, ↓reduceIte, ProbOracleComp.runWith_bind] at hx
        erw [ProbOracleComp.runWith_query] at hx
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inl, hi, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simpa only [hF, ↓reduceIte] using goodInv_hcomSub_proveAnd hInv hi idA idB idD
      · simp only [hF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simpa only [hF, Bool.false_eq_true, ↓reduceIte] using
          goodInv_hcomSub_proveAnd hInv hi idA idB idD
    | queryCommit _ | queryOpen _ =>
      simp only [simHandleHComSub, hi, not_true_eq_false, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      simpa [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver] using hInv
    | queryAnd idA idB idD =>
      simp only [simHandleHComSub, hi, not_true_eq_false, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      have hEq : (sim.simHCom.stepInput i (.queryAnd idA idB idD)).2 = sim.simHCom := by
        simp only [HComAndState.stepInput]
        cases (sim.simHCom.hcom.bank (1 - i)).aborted <;>
          cases sim.simHCom.andSlots (1 - i) idD <;> simp [apply_ite Prod.snd]
      simpa [hEq] using hInv
  · simp only [simHandleHComSub, hi, not_false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv

/-- `GoodInv` is preserved under all slot-`0` (`fHComAnd`) subroutine network queries. -/
private theorem runWith_simHandleHComSub {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track)
    (sq : RoutedNetQ 2 HComAndInput HComAndBackdoor) :
    ∀ x ∈ (ProbOracleComp.runWith (idealPureOracle C)
        (simHandleHComSub C (cap κ) sq sim) ideal).support,
      GoodInv C cap otCap κ x.fst.snd x.snd track := by
  rcases sq with ⟨i, cmd⟩ | bq
  · exact runWith_simHandleHComSub_input hInv i cmd
  · rintro ⟨⟨_, sim'⟩, ideal'⟩ hx
    rcases bq with ⟨p, hq⟩ | ⟨p, idD⟩ | ⟨p, idD⟩ | ⟨p, idD⟩
    · cases hq with
      | queryCommit id =>
        obtain ⟨s1, hs1, hInv1, _⟩ := runWith_simSyncCommit_sync hInv p id
        simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hs1, PMF.pure_bind,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simpa [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
          using hInv1
      | queryOpen ids =>
        obtain ⟨s1, hs1, hInv1, _⟩ := runWith_simSyncOpen_sync hInv p ids
        simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hs1, PMF.pure_bind,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simpa [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
          using hInv1
      | deliverCommit id =>
        obtain ⟨s1, hs1, hInv1, hSync⟩ := runWith_simSyncCommit_sync hInv p id
        simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hs1, PMF.pure_bind] at hx
        by_cases hid : id < cap κ
        · simp only [hid, ↓reduceIte, ProbOracleComp.runWith_bind] at hx
          erw [ProbOracleComp.runWith_query] at hx
          simp only [idealPureOracle, PMF.pure_bind, routedPure_inr,
            ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩
          simpa only [hid, ↓reduceIte] using goodInv_hcomSub_deliverCommit hInv1 p id hSync
        · simp only [hid, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
            PMF.pure_bind, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩
          simpa only [hid, ↓reduceIte] using goodInv_hcomSub_deliverCommit hInv1 p id hSync
      | deliverOpen ids =>
        obtain ⟨s1, hs1, hInv1, hSync⟩ := runWith_simSyncOpen_sync hInv p ids
        simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hs1, PMF.pure_bind] at hx
        by_cases hids : ids.all (· < cap κ) = true
        · simp only [hids, ↓reduceIte, ProbOracleComp.runWith_bind] at hx
          erw [ProbOracleComp.runWith_query] at hx
          simp only [idealPureOracle, PMF.pure_bind, routedPure_inr,
            ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩
          simpa only [hids, ↓reduceIte] using goodInv_hcomSub_deliverOpen hInv1 p ids hSync
        · simp only [hids, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩
          simpa only [hids, Bool.false_eq_true, ↓reduceIte] using
            goodInv_hcomSub_deliverOpen hInv1 p ids hSync
      | abort =>
        simp only [simHandleHComSub, ProbOracleComp.runWith_bind] at hx
        erw [ProbOracleComp.runWith_query] at hx
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inr,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact goodInv_hcomSub_abort hInv p
    · obtain ⟨s1, hs1, hInv1, _⟩ := runWith_simSyncAnd_sync hInv p idD
      simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hs1, PMF.pure_bind,
        ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      have hEq : (s1.simHCom.stepBackdoor (.queryAnd p idD)).2 = s1.simHCom := by
        simp only [HComAndState.stepBackdoor]; cases s1.simHCom.andSlots p idD <;> rfl
      simpa [hEq] using hInv1
    · obtain ⟨s1, hs1, hInv1, hSync⟩ := runWith_simSyncAnd_sync hInv p idD
      simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hs1, PMF.pure_bind] at hx
      by_cases hlt : idD < cap κ
      · simp only [hlt, ↓reduceIte, ProbOracleComp.runWith_bind] at hx
        erw [ProbOracleComp.runWith_query] at hx
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inr,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simpa only [hlt, ↓reduceIte] using goodInv_hcomSub_deliverAnd hInv1 p idD hSync
      · simp only [hlt, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
          PMF.pure_bind, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simpa only [hlt, ↓reduceIte] using goodInv_hcomSub_deliverAnd hInv1 p idD hSync
    · obtain ⟨s1, hs1, hInv1, hSync⟩ := runWith_simSyncAnd_sync hInv p idD
      simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hs1, PMF.pure_bind] at hx
      split_ifs at hx with hF
      · rw [ProbOracleComp.runWith_bind] at hx
        erw [ProbOracleComp.runWith_query] at hx
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inr,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        have hRes := goodInv_hcomSub_abortAnd hInv1 p idD hSync
        dsimp only at hRes
        split_ifs at hRes with hF'
        · exact hRes
        · exfalso; apply hF'
          cases h0 : s1.simHCom.andSlots p idD <;>
            simp only [h0, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
              Bool.false_eq_true, decide_eq_true_eq] at hF ⊢ <;>
            exact hF
      · rw [ProbOracleComp.runWith_bind] at hx
        simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        have hRes := goodInv_hcomSub_abortAnd hInv1 p idD hSync
        dsimp only at hRes
        split_ifs at hRes with hF'
        · exfalso; apply hF
          cases h0 : s1.simHCom.andSlots p idD <;>
            simp only [h0, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
              Bool.false_eq_true, decide_eq_true_eq] at hF' ⊢ <;>
            exact hF'
        · exact hRes

/-- `midInv` is preserved under slot-`0` (`fHComAnd`) subroutine network queries. -/
theorem midInv_step_sub_hcom (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 HComAndInput HComAndBackdoor) (s : (midMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (midMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((midMachine cap otCap κ C).handle
      (.inr (.inr (.sub 0 sq)))).run s)).support) :
    midInv cap otCap κ C y.2 := by
  cases s with
  | escaped real =>
    exact midInv_escaped_step cap otCap κ C (.inr (.inr (.sub 0 sq))) real y hy
  | good sim ideal track =>
    have hev : Machine.closeEval (((midMachine cap otCap κ C).handle
        (.inr (.inr (.sub 0 sq)))).run (.good sim ideal track)) =
        (ProbOracleComp.runWith (idealPureOracle C)
          (simHandleHComSub C (cap κ) sq sim) ideal).bind fun x =>
            PMF.pure (.inr (.inr ⟨0, x.fst.fst⟩), .good x.fst.snd x.snd track) := by
      change Machine.closeEval (ProbOracleComp.sample _) = _
      erw [Machine.closeEval_sample, ProbComp.eval_bind, eval_runWithIdealPure]
      have hm : (((comOTSim cap otCap κ C).handle (.inr (.sub 0 sq))).run sim) =
          (fun p => (.inr (.inr ⟨0, p.1⟩), p.2)) <$> simHandleHComSub C (cap κ) sq sim := rfl
      erw [hm, ProbOracleComp.runWith_map, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun _ => ?_)
      simp only [shouldEscape, updateTrack, Bool.false_eq_true, ↓reduceIte]
      exact ProbComp.eval_pure _
    erw [hev, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hyEq⟩ := hy
    rw [PMF.mem_support_pure_iff] at hyEq
    rw [hyEq]
    exact runWith_simHandleHComSub hs sq x hx

end Cslib.Crypto.Protocols.UC
