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
import CslibFrontier.Tactic.UpdateSimp

/-!
# Hop 1 (`comOTProtocol` ↔ `midMachine`): Shared `realOf` and Sync Frame Lemmas

This internal proof-support module provides the foundational `realOf` extensionality, congruence,
simulator-sync (`simSyncCommit`, `simSyncOpen`, `simSyncAnd`, `simSyncOT`), and `setABit` tape
transport lemmas shared across all Hop 1 intertwining modules.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Shared `PMF` and `realOf` frame helpers -/

private theorem pmf_pure_inj {α : Type*} {a b : α} : PMF.pure a = PMF.pure b ↔ a = b :=
  ⟨fun h => by
    have h0 := congrArg (fun p : PMF α => p a) h
    simp only [PMF.pure_apply, ↓reduceIte] at h0
    by_contra hne
    simp [hne] at h0,
   congrArg PMF.pure⟩

/-- An in-range scratch slot `id ∈ [c, c + oc * comOTStride κ)` decodes to `slotOTId < oc`. -/
theorem slotOTId_lt_of_lt {c oc κ id : ℕ} (hge : c ≤ id)
    (hlt : id < c + oc * comOTStride κ) : slotOTId c κ id < oc := by
  unfold slotOTId
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)

private theorem realOf_ext {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState}
    {track₁ track₂ : MidTrack} {τ₁ τ₂ : FullTape oc κ}
    (hPB : ∀ p ∉ C, ∀ id < c,
      (ideal₁.hcomAnd.hcom.bank p).bits id = (ideal₂.hcomAnd.hcom.bank p).bits id)
    (hSAnn : ∀ s ∉ C, ∀ ot, (ideal₁.otSlots s ot).senderSub = (ideal₂.otSlots s ot).senderSub)
    (hRAnn : ∀ s, (1 - s) ∉ C → ∀ ot,
      (ideal₁.otSlots s ot).recvSub = (ideal₂.otSlots s ot).recvSub)
    (hCR : sim₁.simSentCoinR = sim₂.simSentCoinR)
    (hSPh : ∀ s ot,
      realSenderPhase C c κ s ot sim₁ ideal₁ (track₁ s ot) (getSlotTape τ₁ s ot) =
      realSenderPhase C c κ s ot sim₂ ideal₂ (track₂ s ot) (getSlotTape τ₂ s ot))
    (hRPh : ∀ s ot,
      realRecvPhase C c κ s ot sim₁ ideal₁ (track₁ s ot) (getSlotTape τ₁ s ot) =
      realRecvPhase C c κ s ot sim₂ ideal₂ (track₂ s ot) (getSlotTape τ₂ s ot))
    (hBank : ∀ p, realBank C c oc κ sim₁ ideal₁ track₁ τ₁ p =
      realBank C c oc κ sim₂ ideal₂ track₂ τ₂ p)
    (hAnd : ∀ p idD,
      (if p ∉ C ∧ idD < c then ideal₁.hcomAnd.andSlots p idD else sim₁.simHCom.andSlots p idD) =
      (if p ∉ C ∧ idD < c then ideal₂.hcomAnd.andSlots p idD else sim₂.simHCom.andSlots p idD))
    (hFot : ∀ dir sid, realFotEntry C c oc κ sim₁ ideal₁ track₁ τ₁ dir sid =
      realFotEntry C c oc κ sim₂ ideal₂ track₂ τ₂ dir sid) :
    realOf C c oc κ sim₁ ideal₁ track₁ τ₁ = realOf C c oc κ sim₂ ideal₂ track₂ τ₂ := by
  unfold realOf
  congr 1
  · congr 1
    · funext p id; by_cases hp : p ∈ C
      · simp [hp]
      · by_cases hid : id < c <;> simp [hp, hid, hPB p hp]
    · funext s ot; by_cases hs : s ∈ C <;> simp [hs, hSAnn]
    · funext s ot; by_cases hr : (1 - s) ∈ C <;> simp [hr, hRAnn]
    · funext s ot; exact hSPh s ot
    · funext s ot; exact hRPh s ot
  · congr 1
    · congr 1; funext p; exact hBank p
    · funext p idD; exact hAnd p idD
  · funext dir sid; exact hFot dir sid

/-- Shared congruence helper: when `(sim₁, ideal₁)` and `(sim₂, ideal₂)` agree on honest user bits,
OT slots, simulator phases/FOT/ABits, and `uSlot` bits after alignment, then `hyb`, `fot`, and
every in-range `effScratchBit` coincide identically. -/
private theorem realSenderPhase_congr_mk {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState} {track : MidTrack}
    {s : Fin 2} {ot : ℕ} {τ : FullTape (otCap κ) κ}
    (hInv : GoodInv C cap otCap κ sim₁ ideal₁ track)
    (hs : s ∉ C) (hS : sim₂.simSender s ot = sim₁.simSender s ot)
    (hOT : ideal₂.otSlots s ot = ideal₁.otSlots s ot)
    (hMk : ∀ d rc cc, (ideal₁.otSlots s ot).senderSub = some ⟨d.slot0, d.slot1, d.slotOut⟩ →
      realSenderData C (cap κ) κ s ot sim₂ ideal₂ (track s ot) (getSlotTape τ s ot) d rc cc =
        realSenderData C (cap κ) κ s ot sim₁ ideal₁ (track s ot) (getSlotTape τ s ot) d rc cc) :
    realSenderPhase C (cap κ) κ s ot sim₂ ideal₂ (track s ot) (getSlotTape τ s ot) =
      realSenderPhase C (cap κ) κ s ot sim₁ ideal₁ (track s ot) (getSlotTape τ s ot) := by
  unfold realSenderPhase; simp only [hs, ↓reduceIte, hS, hOT]
  by_cases hot : ot < otCap κ
  · have hMkD : ∀ d rc cc, (sim₁.simSender s ot).data? = some d →
        realSenderData C (cap κ) κ s ot sim₂ ideal₂ (track s ot) (getSlotTape τ s ot) d rc cc =
          realSenderData C (cap κ) κ s ot sim₁ ideal₁ (track s ot) (getSlotTape τ s ot) d rc cc :=
      fun d rc cc hd => hMk d rc cc ((hInv.senderSlot s hs ot hot).dataSub d hd)
    cases hph : sim₁.simSender s ot with
    | idle =>
      cases hSub : (ideal₁.otSlots s ot).senderSub with
      | none => rfl
      | some sub => exact congrArg (fun x => SenderOTPhase.rotSend x 0) (hMk _ 0 0 hSub)
    | done _ _ | aborted => rfl
    | _ =>
      dsimp only
      rw [hMkD _ _ _ (by simp [hph, SimSenderPhase.data?])]
  · have ho := hInv.outOfRangeIdle s ot (by omega); simp [ho.1, ho.2.2.2.2.1]

private theorem realRecvPhase_congr_mk {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState} {track : MidTrack}
    {s : Fin 2} {ot : ℕ} {τ : FullTape (otCap κ) κ}
    (hInv : GoodInv C cap otCap κ sim₁ ideal₁ track)
    (hr : (1 - s) ∉ C) (hR : sim₂.simRecv s ot = sim₁.simRecv s ot)
    (hOT : ideal₂.otSlots s ot = ideal₁.otSlots s ot)
    (hMk : ∀ d bc yc hu wc, (ideal₁.otSlots s ot).recvSub = some ⟨d.slotC, d.slotOut⟩ →
      realRecvData C (cap κ) κ s ot sim₂ ideal₂ (track s ot) (getSlotTape τ s ot) d bc yc hu wc =
        realRecvData C (cap κ) κ s ot sim₁ ideal₁ (track s ot) (getSlotTape τ s ot) d bc yc hu wc) :
    realRecvPhase C (cap κ) κ s ot sim₂ ideal₂ (track s ot) (getSlotTape τ s ot) =
      realRecvPhase C (cap κ) κ s ot sim₁ ideal₁ (track s ot) (getSlotTape τ s ot) := by
  unfold realRecvPhase; simp only [hr, ↓reduceIte, hR, hOT]
  by_cases hot : ot < otCap κ
  · have hMkD : ∀ d bc yc hu wc, (sim₁.simRecv s ot).data? = some d →
        realRecvData C (cap κ) κ s ot sim₂ ideal₂ (track s ot) (getSlotTape τ s ot) d bc yc hu wc =
          realRecvData C (cap κ) κ s ot sim₁ ideal₁ (track s ot) (getSlotTape τ s ot)
            d bc yc hu wc :=
      fun d bc yc hu wc hd => hMk d bc yc hu wc ((hInv.recvSlot s hr ot hot).dataSub d hd)
    cases hph : sim₁.simRecv s ot with
    | idle =>
      cases hSub : (ideal₁.otSlots s ot).recvSub with
      | none => rfl
      | some sub =>
        exact congrArg (fun x => RecvOTPhase.rotChoose x 0) (hMk _ 0 0 false 0 hSub)
    | done _ _ _ | aborted => rfl
    | _ =>
      dsimp only
      rw [hMkD _ _ _ _ _ (by simp [hph, SimRecvPhase.data?])]
  · have ho := hInv.outOfRangeIdle s ot (by omega); simp [ho.2.1, ho.2.2.2.2.1]

private theorem realOf_parts_of_hcom_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim₁ ideal₁ track)
    (hFOT : sim₂.simFOT = sim₁.simFOT) (hAB : sim₂.simABits = sim₁.simABits)
    (hS : sim₂.simSender = sim₁.simSender) (hR : sim₂.simRecv = sim₁.simRecv)
    (hCR : sim₂.simSentCoinR = sim₁.simSentCoinR) (hOT : ideal₂.otSlots = ideal₁.otSlots)
    (hHonIdBits : ∀ p ∉ C, ∀ id < cap κ,
      (ideal₂.hcomAnd.hcom.bank p).bits id = (ideal₁.hcomAnd.hcom.bank p).bits id)
    (hU : ∀ s ∉ C, ∀ ot < otCap κ,
      (1 < (track s ot).sOpenedAlign ∨ (track s ot).sOpenedE = true) →
      (sim₂.simHCom.hcom.bank (1 - s)).bits (uSlot (cap κ) κ ot) =
        (sim₁.simHCom.hcom.bank (1 - s)).bits (uSlot (cap κ) κ ot))
    (τ : FullTape (otCap κ) κ) :
    (realOf C (cap κ) (otCap κ) κ sim₂ ideal₂ track τ).hyb =
      (realOf C (cap κ) (otCap κ) κ sim₁ ideal₁ track τ).hyb ∧
    (realOf C (cap κ) (otCap κ) κ sim₂ ideal₂ track τ).fot =
      (realOf C (cap κ) (otCap κ) κ sim₁ ideal₁ track τ).fot ∧
    ∀ p ∉ C, ∀ id, cap κ ≤ id → id < cap κ + otCap κ * comOTStride κ →
      effScratchBit C (cap κ) (otCap κ) κ sim₂ ideal₂ track τ p id =
        effScratchBit C (cap κ) (otCap κ) κ sim₁ ideal₁ track τ p id := by
  have hChoice : ∀ s ot, (1 - s) ∉ C → ot < otCap κ →
      idealChoiceBit s ot ideal₂ = idealChoiceBit s ot ideal₁ := fun s ot hr hot => by
    unfold idealChoiceBit; rw [hOT]
    cases hSub : (ideal₁.otSlots s ot).recvSub with
    | none => rfl
    | some sub =>
      dsimp only
      rw [hHonIdBits (1 - s) hr sub.slotC ((hInv.recvSlot s hr ot hot).idealSubValid sub hSub).1]
  have hTarg : ∀ s ot, s ∉ C → ot < otCap κ → ∀ br,
      targetE s ot ideal₂ (track s ot) br = targetE s ot ideal₁ (track s ot) br :=
    fun s ot hs hot br => by
      unfold targetE; rw [hOT]
      cases hSub : (ideal₁.otSlots s ot).senderSub with
      | none => rfl
      | some sub =>
        dsimp only
        have hv := (hInv.senderSlot s hs ot hot).idealSubValid sub hSub
        rw [hHonIdBits s hs sub.slot0 hv.1, hHonIdBits s hs sub.slot1 hv.2.1]
  have hA : ∀ s ∉ C, ∀ ot < otCap κ, ∀ r b,
      effA C (cap κ) κ s ot sim₂ ideal₂ (track s ot) (getSlotTape τ s ot) r b =
        effA C (cap κ) κ s ot sim₁ ideal₁ (track s ot) (getSlotTape τ s ot) r b :=
    fun s hs ot hot =>
      effA_congr (by rw [hAB]) (fun hP => hU s hs ot hot hP) (fun _ => hTarg s ot hs hot) rfl
  have hB : ∀ s, (1 - s) ∉ C → ∀ ot < otCap κ, ∀ r,
      effB C κ s ot ideal₂ (track s ot) (getSlotTape τ s ot) r =
        effB C κ s ot ideal₁ (track s ot) (getSlotTape τ s ot) r := fun s hr ot hot r => by
    unfold effB effU; dsimp only; rw [hChoice s ot hr hot]
  refine ⟨?_, ?_, ?_⟩
  · unfold realOf; dsimp only; congr 1
    · funext p id; by_cases hp : p ∈ C
      · simp [hp]
      · by_cases hid : id < cap κ <;> simp [hp, hid, hHonIdBits p hp]
    · funext s ot; simp [hOT]
    · funext s ot; simp [hOT]
    · funext s ot; by_cases hs : s ∈ C
      · simp [realSenderPhase, hs]
      · refine realSenderPhase_congr_mk hInv hs (congrFun (congrFun hS s) ot)
          (congrFun (congrFun hOT s) ot) fun d rc cc hSub => ?_
        by_cases hot : ot < otCap κ
        · have hv := (hInv.senderSlot s hs ot hot).idealSubValid _ hSub
          unfold realSenderData
          simp only [hHonIdBits s hs d.slot0 hv.1, hHonIdBits s hs d.slot1 hv.2.1, hA s hs ot hot]
        · have := (hInv.outOfRangeIdle s ot (by omega)).2.2.2.2.1; rw [this] at hSub; cases hSub
    · funext s ot; by_cases hr : (1 - s) ∈ C
      · simp [realRecvPhase, hr]
      · refine realRecvPhase_congr_mk hInv hr (congrFun (congrFun hR s) ot)
          (congrFun (congrFun hOT s) ot) fun d bc yc hu wc hSub => ?_
        by_cases hot : ot < otCap κ
        · have hY : ∀ r, effY C (cap κ) κ s ot sim₂ ideal₂ (track s ot) (getSlotTape τ s ot) r =
              effY C (cap κ) κ s ot sim₁ ideal₁ (track s ot) (getSlotTape τ s ot) r := fun r => by
            unfold effY; dsimp only; rw [hB s hr ot hot]; split_ifs with hsC
            · rw [hFOT]
            · exact hA s hsC ot hot r _
          have hZ : effZ C (cap κ) κ s ot sim₂ ideal₂ (track s ot) (getSlotTape τ s ot) =
              effZ C (cap κ) κ s ot sim₁ ideal₁ (track s ot) (getSlotTape τ s ot) :=
            funext fun j => by
              unfold effZ effBlockY effU; dsimp only
              by_cases hj : j < majWidth κ
              · simp only [hj, ↓reduceIte]
                rw [xorRange_congr fun k _ => hY _, hChoice s ot hr hot]
              · simp only [hj, ↓reduceIte]
          have hv := (hInv.recvSlot s hr ot hot).idealSubValid _ hSub
          unfold realRecvData effWire effU
          simp only [hHonIdBits (1 - s) hr d.slotC hv.1, hB s hr ot hot, hY,
            hChoice s ot hr hot, hZ]
        · have := (hInv.outOfRangeIdle s ot (by omega)).2.2.2.2.1; rw [this] at hSub; cases hSub
  · funext dir sid; dsimp only [realOf]; unfold realFotEntry; rw [hFOT]
    cases sim₁.simFOT dir sid with
    | none => rfl
    | some st =>
      simp only [Option.map_some, Option.some.injEq]
      by_cases hRng : (decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
          decide (sid.idx < privRep κ)) = true
      · simp only [hRng, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng
        congr 1
        · by_cases hd : dir ∈ C
          · simp [hd]
          · simp [hd, hA dir hd sid.otId hRng.1.1]
        · by_cases hr : (1 - dir) ∈ C
          · simp [hr]
          · simp [hr, hB dir hr sid.otId hRng.1.1]
      · simp only [hRng, Bool.false_eq_true, ↓reduceIte]
  · intro p hp id hge hlt
    have hot := slotOTId_lt_of_lt hge hlt
    exact effScratchBit_congr hp (fun s' hs' => hA s' hs' _ hot)
      (fun _ _ _ => by rw [hFOT]) (fun _ => rfl)
      (hChoice (1 - p) _ (by rwa [fin2_sub_self]) hot)

private theorem realOf_hcom_eq_of_parts {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState} {track : MidTrack}
    {τ : FullTape (otCap κ) κ} {hcom' : HComAndState}
    (hHyb : (realOf C (cap κ) (otCap κ) κ sim₂ ideal₂ track τ).hyb =
      (realOf C (cap κ) (otCap κ) κ sim₁ ideal₁ track τ).hyb)
    (hFot : (realOf C (cap κ) (otCap κ) κ sim₂ ideal₂ track τ).fot =
      (realOf C (cap κ) (otCap κ) κ sim₁ ideal₁ track τ).fot)
    (hBank : ∀ q, realBank C (cap κ) (otCap κ) κ sim₂ ideal₂ track τ q = hcom'.hcom.bank q)
    (hAnd : ∀ q d',
      (if q ∉ C ∧ d' < cap κ then ideal₂.hcomAnd.andSlots q d' else sim₂.simHCom.andSlots q d') =
        hcom'.andSlots q d') :
    realOf C (cap κ) (otCap κ) κ sim₂ ideal₂ track τ =
      { realOf C (cap κ) (otCap κ) κ sim₁ ideal₁ track τ with hcom := hcom' } := by
  have hHCom : (realOf C (cap κ) (otCap κ) κ sim₂ ideal₂ track τ).hcom = hcom' := by
    cases hcom' with
    | mk hc aS =>
      cases hc with
      | mk bk =>
        dsimp only [realOf]; congr 1
        · congr 1; funext q; exact hBank q
        · funext q d'; exact hAnd q d'
  cases h1 : realOf C (cap κ) (otCap κ) κ sim₂ ideal₂ track τ
  cases h2 : realOf C (cap κ) (otCap κ) κ sim₁ ideal₁ track τ
  rw [h1, h2] at hHyb hFot
  rw [h1] at hHCom
  dsimp only at hHyb hFot hHCom
  subst hHyb; subst hFot; subst hHCom; rfl

private theorem realOf_commitSlot_user {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {p : Fin 2} (hp : p ∉ C)
    {id : ℕ} (hid : id < cap κ) (τ : FullTape (otCap κ) κ) :
    realOf C (cap κ) (otCap κ) κ (sim.commitSlot p id false) ideal track τ =
      realOf C (cap κ) (otCap κ) κ sim ideal track τ := by
  have hParts := realOf_parts_of_hcom_eq (sim₂ := sim.commitSlot p id false) hInv
    rfl rfl rfl rfl rfl rfl (fun _ _ _ _ => rfl)
    (fun s _ ot _ _ => by
      by_cases h1 : 1 - s = p
      · rw [h1]; dsimp only [ComOTSimState.commitSlot, ComOTSimState.setBank]
        rw [Function.update_self]; dsimp only; unfold uSlot otBase; update_simp
      · simp [ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne h1]) τ
  exact realOf_hcom_eq_of_parts hParts.1 hParts.2.1 (fun q => by
    by_cases hqp : q = p
    · subst hqp
      have hEq : (sim.commitSlot q id false).simHCom.hcom.bank q =
          { sim.simHCom.hcom.bank q with
            bits := Function.update (sim.simHCom.hcom.bank q).bits id (some false) } := by
        simp [ComOTSimState.commitSlot, ComOTSimState.setBank]
      dsimp only [realOf]; unfold realBank
      simp only [hp, ↓reduceIte, hEq, HComState.mk.injEq, true_and, and_true]
      funext j; by_cases hj : j < cap κ
      · simp [hj]
      · simp only [hj, ↓reduceIte, Function.update_of_ne (show j ≠ id by omega)]
        cases hs : (sim.simHCom.hcom.bank q).bits j
        · rfl
        · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
          exact hParts.2.2 q hp j (by omega) ((hInv.bankRel q).simBitsLt j (by simp [hs]))
    · have hne : (sim.commitSlot p id false).simHCom.hcom.bank q = sim.simHCom.hcom.bank q := by
        simp [ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hqp]
      dsimp only [realOf]; unfold realBank; by_cases hqC : q ∈ C
      · simp [hqC, hne]
      · simp only [hqC, ↓reduceIte, hne, HComState.mk.injEq, true_and, and_true]
        funext j; by_cases hj : j < cap κ
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          cases hs : (sim.simHCom.hcom.bank q).bits j
          · rfl
          · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            exact hParts.2.2 q hqC j (by omega) ((hInv.bankRel q).simBitsLt j (by simp [hs])))
    (fun _ _ => rfl)

private theorem realOf_openSlot_user {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {p : Fin 2} (hp : p ∉ C)
    {ids : List ℕ} {v : Bool} (hids : ids.all (· < cap κ) = true) (τ : FullTape (otCap κ) κ) :
    realOf C (cap κ) (otCap κ) κ (sim.openSlot p ids v) ideal track τ =
      realOf C (cap κ) (otCap κ) κ sim ideal track τ := by
  have hBits : ∀ q, ((sim.openSlot p ids v).simHCom.hcom.bank q).bits =
      (sim.simHCom.hcom.bank q).bits := fun q => by
    by_cases hqp : q = p <;> simp [ComOTSimState.openSlot, ComOTSimState.setBank, hqp]
  have hParts := realOf_parts_of_hcom_eq (sim₂ := sim.openSlot p ids v) hInv rfl rfl rfl rfl rfl
    rfl (fun _ _ _ _ => rfl) (fun s _ ot _ _ => congrFun (hBits (1 - s)) _) τ
  exact realOf_hcom_eq_of_parts hParts.1 hParts.2.1 (fun q => by
    by_cases hqp : q = p
    · subst hqp
      have hEq : (sim.openSlot q ids v).simHCom.hcom.bank q =
          { sim.simHCom.hcom.bank q with
            opened := Function.update (sim.simHCom.hcom.bank q).opened ids (some v) } := by
        simp [ComOTSimState.openSlot, ComOTSimState.setBank]
      dsimp only [realOf]; unfold realBank
      simp only [hp, ↓reduceIte, hEq, HComState.mk.injEq, true_and, and_true]
      refine ⟨funext fun j => ?_, funext fun l => ?_⟩
      · by_cases hj : j < cap κ
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          cases hs : (sim.simHCom.hcom.bank q).bits j
          · rfl
          · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            exact hParts.2.2 q hp j (by omega) ((hInv.bankRel q).simBitsLt j (by simp [hs]))
      · by_cases hl : l.all (· < cap κ) = true
        · simp [hl]
        · simp only [hl]
          exact Function.update_of_ne (fun h => hl (by subst h; exact hids)) _ _
    · have hne : (sim.openSlot p ids v).simHCom.hcom.bank q = sim.simHCom.hcom.bank q := by
        simp [ComOTSimState.openSlot, ComOTSimState.setBank, Function.update_of_ne hqp]
      dsimp only [realOf]; unfold realBank; by_cases hqC : q ∈ C
      · simp [hqC, hne]
      · simp only [hqC, ↓reduceIte, hne, HComState.mk.injEq, true_and, and_true]
        funext j; by_cases hj : j < cap κ
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          cases hs : (sim.simHCom.hcom.bank q).bits j
          · rfl
          · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            exact hParts.2.2 q hqC j (by omega) ((hInv.bankRel q).simBitsLt j (by simp [hs])))
    (fun _ _ => rfl)

private theorem realOf_setAnd_user {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack} {τ : FullTape oc κ}
    {p : Fin 2} (hp : p ∉ C) {idD : ℕ} (hidD : idD < c) (st : AndSlotState) :
    realOf C c oc κ { sim with simHCom := sim.simHCom.setAnd p idD st } ideal track τ =
      realOf C c oc κ sim ideal track τ := by
  refine realOf_ext (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun q d' => ?_) (fun _ _ => rfl)
  by_cases h : q ∉ C ∧ d' < c
  · simp [h]
  · simp only [h, ↓reduceIte, HComAndState.setAnd]
    by_cases hqp : q = p
    · subst hqp; rw [Function.update_self]
      exact Function.update_of_ne (fun hd => by subst hd; exact h ⟨hp, hidD⟩) _ _
    · rw [Function.update_of_ne hqp]

private theorem realOf_activateSender {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack} {τ : FullTape oc κ}
    {sender : Fin 2} {otId : ℕ} {sub : ComOTSenderSub}
    (hIdle : sim.simSender sender otId = .idle)
    (hSub : (ideal.otSlots sender otId).senderSub = some sub) :
    let s' : ComOTSimState :=
      { sim with
        simSenderAnn := Function.update sim.simSenderAnn sender
          (Function.update (sim.simSenderAnn sender) otId (some sub)) }
    let d : SimSenderData := { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut }
    realOf C c oc κ (s'.setSender sender otId (.rotSend d 0)) ideal track τ =
      realOf C c oc κ sim ideal track τ := by
  intro s' d
  refine realOf_ext (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (fun s ot => ?_) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  unfold realSenderPhase; by_cases hs : s ∈ C
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    by_cases hEq : sender = s ∧ otId = ot
    · rcases hEq with ⟨rfl, rfl⟩
      simp only [ComOTSimState.setSender, Function.update_self, hIdle, hSub, d, s']
      rfl
    · have hne : s ≠ sender ∨ ot ≠ otId := (not_and_or.mp hEq).imp Ne.symm Ne.symm
      have hPh : (s'.setSender sender otId (.rotSend d 0)).simSender s ot = sim.simSender s ot := by
        simp only [ComOTSimState.setSender, s']
        exact update₂_of_ne _ sender s otId ot _ hne
      rw [hPh]
      cases sim.simSender s ot <;> rfl

private theorem realOf_activateRecv {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack} {τ : FullTape oc κ}
    {sender : Fin 2} {otId : ℕ} {sub : ComOTRecvSub}
    (hIdle : sim.simRecv sender otId = .idle)
    (hSub : (ideal.otSlots sender otId).recvSub = some sub) :
    let s' : ComOTSimState :=
      { sim with
        simRecvAnn := Function.update sim.simRecvAnn sender
          (Function.update (sim.simRecvAnn sender) otId (some sub)) }
    let d : SimRecvData := { slotC := sub.slotC, slotOut := sub.slotOut }
    realOf C c oc κ (s'.setRecv sender otId (.rotChoose d 0)) ideal track τ =
      realOf C c oc κ sim ideal track τ := by
  intro s' d
  refine realOf_ext (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (fun _ _ => rfl) (fun s ot => ?_) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  unfold realRecvPhase; by_cases hr : (1 - s) ∈ C
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    by_cases hEq : sender = s ∧ otId = ot
    · rcases hEq with ⟨rfl, rfl⟩
      simp only [ComOTSimState.setRecv, Function.update_self, hIdle, hSub, d, s']
      rfl
    · have hne : s ≠ sender ∨ ot ≠ otId := (not_and_or.mp hEq).imp Ne.symm Ne.symm
      have hPh : (s'.setRecv sender otId (.rotChoose d 0)).simRecv s ot = sim.simRecv s ot := by
        simp only [ComOTSimState.setRecv, s']
        exact update₂_of_ne _ sender s otId ot _ hne
      rw [hPh]
      cases sim.simRecv s ot <;> rfl

private theorem runWith_simSyncCommit_realOf {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (id : ℕ) :
    ∃ sim', ProbOracleComp.runWith (idealPureOracle C)
        (simSyncCommit C (cap κ) p id sim) ideal = PMF.pure (sim', ideal) ∧
      GoodInv C cap otCap κ sim' ideal track ∧
      (∀ τ, realOf C (cap κ) (otCap κ) κ sim' ideal track τ =
        realOf C (cap κ) (otCap κ) κ sim ideal track τ) ∧
      (id < cap κ → ((sim'.simHCom.hcom.bank p).bits id).isSome =
        ((ideal.hcomAnd.hcom.bank p).bits id).isSome) := by
  obtain ⟨sim', hRun, hInv', hSync⟩ := runWith_simSyncCommit_sync hInv p id
  refine ⟨sim', hRun, hInv', fun τ => ?_, hSync⟩
  unfold simSyncCommit at hRun
  by_cases hCond : (decide (p ∈ C) || !decide (id < cap κ) ||
      ((sim.simHCom.hcom.bank p).bits id).isSome) = true
  · simp only [hCond, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_pure_inj, Prod.mk.injEq] at hRun
    rw [hRun.1]
  · have hCondF : (decide (p ∈ C) || !decide (id < cap κ) ||
        ((sim.simHCom.hcom.bank p).bits id).isSome) = false := Bool.eq_false_iff.mpr hCond
    simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hRun
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      not_or, not_not] at hCond
    rw [ProbOracleComp.runWith_bind] at hRun; erw [ProbOracleComp.runWith_query] at hRun
    simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ComOTState.stepBackdoor,
      HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
      ProbOracleComp.runWith_pure, pmf_pure_inj, Prod.mk.injEq] at hRun
    split_ifs at hRun
    · simp only [Option.map_some, HComOutput.toAnd] at hRun
      rw [← hRun.1]; exact realOf_commitSlot_user hInv hCond.1.1 hCond.1.2 τ
    · simp only [Option.map_some, HComOutput.toAnd] at hRun; rw [← hRun.1]
    · simp only [Option.map_none] at hRun; rw [← hRun.1]

private theorem runWith_simSyncOpen_realOf {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (ids : List ℕ) :
    ∃ sim', ProbOracleComp.runWith (idealPureOracle C)
        (simSyncOpen C (cap κ) p ids sim) ideal = PMF.pure (sim', ideal) ∧
      GoodInv C cap otCap κ sim' ideal track ∧
      (∀ τ, realOf C (cap κ) (otCap κ) κ sim' ideal track τ =
        realOf C (cap κ) (otCap κ) κ sim ideal track τ) ∧
      (ids.all (· < cap κ) = true → ((sim'.simHCom.hcom.bank p).opened ids).isSome =
        ((ideal.hcomAnd.hcom.bank p).opened ids).isSome) := by
  obtain ⟨sim', hRun, hInv', hSync⟩ := runWith_simSyncOpen_sync hInv p ids
  refine ⟨sim', hRun, hInv', fun τ => ?_, hSync⟩
  unfold simSyncOpen at hRun
  by_cases hCond : (decide (p ∈ C) || !ids.all (· < cap κ) ||
      ((sim.simHCom.hcom.bank p).opened ids).isSome) = true
  · simp only [hCond, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_pure_inj, Prod.mk.injEq] at hRun
    rw [hRun.1]
  · have hCondF : (decide (p ∈ C) || !ids.all (· < cap κ) ||
        ((sim.simHCom.hcom.bank p).opened ids).isSome) = false := Bool.eq_false_iff.mpr hCond
    simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hRun
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hCond
    have hids : ids.all (· < cap κ) = true := by
      cases h : ids.all (· < cap κ) <;> [exact absurd h hCond.1.2; rfl]
    rw [ProbOracleComp.runWith_bind] at hRun; erw [ProbOracleComp.runWith_query] at hRun
    simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ComOTState.stepBackdoor,
      HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
      ProbOracleComp.runWith_pure, pmf_pure_inj, Prod.mk.injEq] at hRun
    cases hop : (ideal.hcomAnd.hcom.bank p).opened ids with
    | some v =>
      simp only [hop, Option.map_some, HComOutput.toAnd] at hRun
      rw [← hRun.1]; exact realOf_openSlot_user hInv hCond.1.1 hids τ
    | none =>
      split_ifs at hRun <;>
        (simp only [hop, Option.map_none, Option.map_some, HComOutput.toAnd] at hRun; rw [← hRun.1])

private theorem runWith_simSyncAnd_realOf {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (idD : ℕ) :
    ∃ sim', ProbOracleComp.runWith (idealPureOracle C)
        (simSyncAnd C (cap κ) p idD sim) ideal = PMF.pure (sim', ideal) ∧
      GoodInv C cap otCap κ sim' ideal track ∧
      (∀ τ, realOf C (cap κ) (otCap κ) κ sim' ideal track τ =
        realOf C (cap κ) (otCap κ) κ sim ideal track τ) ∧
      (p ∉ C → idD < cap κ → sim'.simHCom.andSlots p idD = ideal.hcomAnd.andSlots p idD) := by
  obtain ⟨sim', hRun, hInv', hSync⟩ := runWith_simSyncAnd_sync hInv p idD
  refine ⟨sim', hRun, hInv', fun τ => ?_, hSync⟩
  unfold simSyncAnd at hRun
  by_cases hCond : (decide (p ∈ C) || !decide (idD < cap κ) ||
      decide (sim.simHCom.andSlots p idD ≠ .idle)) = true
  · simp only [hCond, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_pure_inj, Prod.mk.injEq] at hRun
    rw [hRun.1]
  · have hCondF : (decide (p ∈ C) || !decide (idD < cap κ) ||
        decide (sim.simHCom.andSlots p idD ≠ .idle)) = false := Bool.eq_false_iff.mpr hCond
    simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hRun
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      not_or, not_not] at hCond
    rw [ProbOracleComp.runWith_bind] at hRun; erw [ProbOracleComp.runWith_query] at hRun
    simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ComOTState.stepBackdoor,
      HComAndState.stepBackdoor, ProbOracleComp.runWith_pure, pmf_pure_inj, Prod.mk.injEq] at hRun
    cases hId : ideal.hcomAnd.andSlots p idD with
    | pending a b =>
      simp only [hId] at hRun; rw [← hRun.1]
      exact realOf_setAnd_user hCond.1.1 hCond.1.2 (.pending a b)
    | verified a b =>
      simp only [hId] at hRun; rw [← hRun.1]
      exact realOf_setAnd_user hCond.1.1 hCond.1.2 (.pending a b)
    | aborted => simp only [hId] at hRun; rw [← hRun.1]
    | idle =>
      split_ifs at hRun <;> (simp only [hId] at hRun; rw [← hRun.1])

private theorem simSyncOT_pure_step (C : Finset (Fin 2)) (oc : ℕ) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) (_hCap : ideal.otCap = oc) :
    let needS := decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone
    let needR := decide ((1 - sender) ∉ C) && (sim.simRecvAnn sender otId).isNone
    let s1 := if needS then
        match (ideal.otSlots sender otId).senderSub with
        | some sub =>
          let s' := { sim with
            simSenderAnn := Function.update sim.simSenderAnn sender
              (Function.update (sim.simSenderAnn sender) otId (some sub)) }
          let d : SimSenderData :=
            { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut }
          match s'.simSender sender otId with
          | .idle => s'.setSender sender otId (.rotSend d 0)
          | _ => s'
        | none => sim
      else sim
    let s2 := if needR then
        match (ideal.otSlots sender otId).recvSub with
        | some sub =>
          let s' := { s1 with
            simRecvAnn := Function.update s1.simRecvAnn sender
              (Function.update (s1.simRecvAnn sender) otId (some sub)) }
          let d : SimRecvData := { slotC := sub.slotC, slotOut := sub.slotOut }
          match s'.simRecv sender otId with
          | .idle => s'.setRecv sender otId (.rotChoose d 0)
          | _ => s'
        | none => s1
      else s1
    ProbOracleComp.runWith (idealPureOracle C) (simSyncOT C oc sender otId sim) ideal =
      PMF.pure (if otId < oc then s2 else sim, ideal) := by
  intro needS needR s1 s2
  unfold simSyncOT; dsimp only
  by_cases hot : otId < oc
  · simp only [hot, decide_true, Bool.not_true, Bool.false_or, ↓reduceIte]
    cases hNone : (!needS && !needR)
    · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind]
      erw [ProbOracleComp.runWith_query]
      simp only [idealPureOracle, routedPure_inr, ComOTState.stepBackdoor,
        ComOTSlotState.status, PMF.pure_bind, ProbOracleComp.runWith_pure]
      rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hNone
      simp only [↓reduceIte, ProbOracleComp.runWith_pure, s2, s1, hNone.1, hNone.2,
        Bool.false_eq_true]
  · simp [hot, ProbOracleComp.runWith_pure]

private theorem runWith_simSyncOT_realOf {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (sender : Fin 2) (otId : ℕ) :
    ∃ sim', ProbOracleComp.runWith (idealPureOracle C)
        (simSyncOT C (otCap κ) sender otId sim) ideal = PMF.pure (sim', ideal) ∧
      GoodInv C cap otCap κ sim' ideal track ∧
      (∀ τ, realOf C (cap κ) (otCap κ) κ sim' ideal track τ =
        realOf C (cap κ) (otCap κ) κ sim ideal track τ) ∧
      (sender ∉ C → otId < otCap κ →
        sim'.simSenderAnn sender otId = (ideal.otSlots sender otId).senderSub) ∧
      ((1 - sender) ∉ C → otId < otCap κ →
        sim'.simRecvAnn sender otId = (ideal.otSlots sender otId).recvSub) := by
  obtain ⟨sim', hRun, hInv'⟩ := runWith_simSyncOT hInv sender otId
  have hStep := simSyncOT_pure_step C (otCap κ) sender otId sim ideal hInv.otCapEq
  rw [hRun, pmf_pure_inj, Prod.mk.injEq] at hStep
  have hSimEq := hStep.1
  refine ⟨sim', hRun, hInv', fun τ => ?_, fun hs hot => ?_, fun hr hot => ?_⟩
  · by_cases hot : otId < otCap κ
    · simp only [hot, ↓reduceIte] at hSimEq; rw [hSimEq]
      let s1 : ComOTSimState :=
        if (decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone) = true then
          match (ideal.otSlots sender otId).senderSub with
          | some sub =>
            let s' : ComOTSimState := { sim with
              simSenderAnn := Function.update sim.simSenderAnn sender
                (Function.update (sim.simSenderAnn sender) otId (some sub)) }
            let d : SimSenderData :=
              { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut }
            match s'.simSender sender otId with
            | .idle => s'.setSender sender otId (.rotSend d 0)
            | _ => s'
          | none => sim
        else sim
      have hs1Eq : realOf C (cap κ) (otCap κ) κ s1 ideal track τ =
          realOf C (cap κ) (otCap κ) κ sim ideal track τ := by
        dsimp only [s1]
        by_cases hS : (decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone) = true
        · simp only [hS, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hS
          cases hSub : (ideal.otSlots sender otId).senderSub with
          | none => rfl
          | some sub =>
            have hIdle := (hInv.senderSlot sender hS.1 otId hot).idleIff.mpr hS.2
            simpa [hIdle] using realOf_activateSender (C := C) (c := cap κ) (oc := otCap κ)
              (κ := κ) (track := track) (τ := τ) hIdle hSub
        · simp only [hS, Bool.false_eq_true, ↓reduceIte]
      have hs1R : s1.simRecv = sim.simRecv := by
        dsimp only [s1]
        by_cases hS : (decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone) = true
        · simp only [hS, ↓reduceIte]; cases (ideal.otSlots sender otId).senderSub with
          | none => rfl
          | some _ => dsimp only; cases sim.simSender sender otId <;> rfl
        · simp only [hS, Bool.false_eq_true, ↓reduceIte]
      change realOf C (cap κ) (otCap κ) κ
          (if (decide ((1 - sender) ∉ C) && (sim.simRecvAnn sender otId).isNone) = true then
            match (ideal.otSlots sender otId).recvSub with
            | some sub =>
              let s' : ComOTSimState := { s1 with
                simRecvAnn := Function.update s1.simRecvAnn sender
                  (Function.update (s1.simRecvAnn sender) otId (some sub)) }
              let d : SimRecvData := { slotC := sub.slotC, slotOut := sub.slotOut }
              match s'.simRecv sender otId with
              | .idle => s'.setRecv sender otId (.rotChoose d 0)
              | _ => s'
            | none => s1
          else s1) ideal track τ = realOf C (cap κ) (otCap κ) κ sim ideal track τ
      by_cases hR : (decide ((1 - sender) ∉ C) && (sim.simRecvAnn sender otId).isNone) = true
      · simp only [hR, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hR
        cases hSub : (ideal.otSlots sender otId).recvSub with
        | none => exact hs1Eq
        | some sub =>
          have hIdle : s1.simRecv sender otId = .idle := by
            rw [hs1R]; exact (hInv.recvSlot sender hR.1 otId hot).idleIff.mpr hR.2
          have hAct := realOf_activateRecv (C := C) (c := cap κ) (oc := otCap κ)
            (κ := κ) (track := track) (τ := τ) hIdle hSub
          refine Eq.trans ?_ hs1Eq; dsimp only; rw [hIdle]; exact hAct
      · simp only [hR, Bool.false_eq_true, ↓reduceIte]; exact hs1Eq
    · simp only [hot, ↓reduceIte] at hSimEq; rw [hSimEq]
  · simp only [hot, ↓reduceIte] at hSimEq; rw [hSimEq]
    have hRPres : ∀ s1 : ComOTSimState,
        (if (decide ((1 - sender) ∉ C) && (sim.simRecvAnn sender otId).isNone) = true then
          match (ideal.otSlots sender otId).recvSub with
          | some sub =>
            let s' : ComOTSimState := { s1 with
              simRecvAnn := Function.update s1.simRecvAnn sender
                (Function.update (s1.simRecvAnn sender) otId (some sub)) }
            let d : SimRecvData := { slotC := sub.slotC, slotOut := sub.slotOut }
            match s'.simRecv sender otId with
            | .idle => s'.setRecv sender otId (.rotChoose d 0)
            | _ => s'
          | none => s1
        else s1).simSenderAnn = s1.simSenderAnn := fun s1 => by
      split_ifs
      · cases (ideal.otSlots sender otId).recvSub with
        | none => rfl
        | some _ => dsimp only; cases s1.simRecv sender otId <;> rfl
      · rfl
    rw [hRPres]
    cases hOld : sim.simSenderAnn sender otId with
    | some sub =>
      simp only [hOld, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ((hInv.senderSlot sender hs otId hot).annMatch sub hOld).1.symm
    | none =>
      have hhs : decide (sender ∉ C) = true := decide_eq_true hs
      simp only [hhs, Option.isNone_none, Bool.and_self, ↓reduceIte]
      cases hSub : (ideal.otSlots sender otId).senderSub with
      | none => exact hOld
      | some sub => dsimp only; cases sim.simSender sender otId <;> simp [ComOTSimState.setSender]
  · simp only [hot, ↓reduceIte] at hSimEq; rw [hSimEq]
    have hSPres : (if (decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone) = true then
        match (ideal.otSlots sender otId).senderSub with
        | some sub =>
          let s' : ComOTSimState := { sim with
            simSenderAnn := Function.update sim.simSenderAnn sender
              (Function.update (sim.simSenderAnn sender) otId (some sub)) }
          let d : SimSenderData :=
            { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut }
          match s'.simSender sender otId with
          | .idle => s'.setSender sender otId (.rotSend d 0)
          | _ => s'
        | none => sim
      else sim).simRecvAnn = sim.simRecvAnn := by
      split_ifs
      · cases (ideal.otSlots sender otId).senderSub with
        | none => rfl
        | some _ => dsimp only; cases sim.simSender sender otId <;> rfl
      · rfl
    cases hOld : sim.simRecvAnn sender otId with
    | some sub =>
      simp only [hOld, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hSPres]
      exact ((hInv.recvSlot sender hr otId hot).annMatch sub hOld).1.symm
    | none =>
      have hhr : decide ((1 - sender) ∉ C) = true := decide_eq_true hr
      simp only [hhr, Option.isNone_none, Bool.and_self, ↓reduceIte]
      cases hSub : (ideal.otSlots sender otId).recvSub with
      | none => rw [hSPres]; exact hOld
      | some sub =>
        dsimp only
        generalize (if (decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone) = true then
          match (ideal.otSlots sender otId).senderSub with
          | some sub =>
            let s' : ComOTSimState := { sim with
              simSenderAnn := Function.update sim.simSenderAnn sender
                (Function.update (sim.simSenderAnn sender) otId (some sub)) }
            let d : SimSenderData :=
              { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut }
            match s'.simSender sender otId with
            | .idle => s'.setSender sender otId (.rotSend d 0)
            | _ => s'
          | none => sim
        else sim).simRecv sender otId = ph
        cases ph <;> simp [ComOTSimState.setRecv]

private theorem getSlotTape_update_eq {oc κ : ℕ} (τ : FullTape oc κ) {sender : Fin 2}
    {otId : ℕ} (hot : otId < oc) (f : SlotTape κ → SlotTape κ) (s' : Fin 2) (ot' : ℕ) :
    getSlotTape (updateSlotTape τ sender ⟨otId, hot⟩ f) s' ot' =
      if s' = sender ∧ ot' = otId then f (getSlotTape τ s' ot') else getSlotTape τ s' ot' := by
  by_cases h : s' = sender ∧ ot' = otId
  · rcases h with ⟨rfl, rfl⟩; simp [getSlotTape, hot, updateSlotTape_self]
  · simp only [h, ↓reduceIte]; exact getSlotTape_update_of_ne τ (not_and_or.mp h) f

private theorem realOf_setABit_eq {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId rIdx : ℕ} {β v : Bool} {sim : ComOTSimState} {ideal : ComOTState}
    {track : MidTrack} {τ : FullTape oc κ} (hot : otId < oc) (hrIdx : rIdx < numRots κ)
    (hnone : sim.simABits sender otId rIdx β = none) :
    realOf C c oc κ (sim.setABit sender otId rIdx β v) ideal track τ =
      realOf C c oc κ sim ideal track
        ((lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v) := by
  let τ' := (lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v
  have hSameOther : ∀ s' ot',
      (getSlotTape τ s' ot').cS = (getSlotTape τ' s' ot').cS ∧
      (getSlotTape τ s' ot').b = (getSlotTape τ' s' ot').b ∧
      (getSlotTape τ s' ot').u = (getSlotTape τ' s' ot').u := fun s' ot' => by
    dsimp only [τ', lensA]; rw [getSlotTape_update_eq]; split_ifs <;> simp
  have hCS : ∀ s' ot' p, effCS κ (track s' ot') (getSlotTape τ s' ot') p =
      effCS κ (track s' ot') (getSlotTape τ' s' ot') p := fun s' ot' p => by
    unfold effCS; rw [(hSameOther s' ot').1]
  have hU : ∀ s' ot', effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') =
      effU s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') := fun s' ot' => by
    unfold effU; rw [(hSameOther s' ot').2.2]
  have hB : ∀ s' ot' r, effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r =
      effB C κ s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') r := fun s' ot' r => by
    unfold effB; dsimp only; rw [hU, (hSameOther s' ot').2.1]
  have hY : ∀ s' ot' r,
      effY C c κ s' ot' (sim.setABit sender otId rIdx β v) ideal (track s' ot')
          (getSlotTape τ s' ot') r =
        effY C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r := fun s' ot' r => by
    unfold effY; dsimp only; rw [hB]
    split_ifs
    · rfl
    · exact effA_setABit_eq hot hrIdx hnone r _
  have hZ : ∀ s' ot',
      effZ C c κ s' ot' (sim.setABit sender otId rIdx β v) ideal (track s' ot')
          (getSlotTape τ s' ot') =
        effZ C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') := fun s' ot' =>
    funext fun j => by
      unfold effZ effBlockY; dsimp only
      by_cases hj : j < majWidth κ
      · simp only [hj, ↓reduceIte]
        rw [xorRange_congr fun k _ => hY s' ot' _, hU]
      · simp only [hj, ↓reduceIte]
  refine realOf_ext (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (fun s' ot' => by
      unfold realSenderPhase; by_cases hs' : s' ∈ C
      · simp [hs']
      · simp only [hs', ↓reduceIte]
        have hD : ∀ d rc cc,
            realSenderData C c κ s' ot' (sim.setABit sender otId rIdx β v) ideal (track s' ot')
              (getSlotTape τ s' ot') d rc cc =
            realSenderData C c κ s' ot' sim ideal (track s' ot')
              (getSlotTape τ' s' ot') d rc cc := fun d rc cc => by
          unfold realSenderData; dsimp only; congr 1
          · funext r; split_ifs <;> [exact effA_setABit_eq hot hrIdx hnone r false; rfl]
          · funext r; split_ifs <;> [exact effA_setABit_eq hot hrIdx hnone r true; rfl]
          · funext p; split_ifs <;> [exact hCS s' ot' p; rfl]
        have hSPh : (sim.setABit sender otId rIdx β v).simSender s' ot' = sim.simSender s' ot' :=
            rfl
        rw [hSPh]
        cases sim.simSender s' ot' with
        | idle => cases (ideal.otSlots s' ot').senderSub <;> simp [hD, τ']
        | _ => simp [hD, τ'])
    (fun s' ot' => by
      unfold realRecvPhase; by_cases hr' : (1 - s') ∈ C
      · simp [hr']
      · simp only [hr', ↓reduceIte]
        have hD : ∀ d bc yc hu wc,
            realRecvData C c κ s' ot' (sim.setABit sender otId rIdx β v) ideal (track s' ot')
              (getSlotTape τ s' ot') d bc yc hu wc =
            realRecvData C c κ s' ot' sim ideal (track s' ot')
              (getSlotTape τ' s' ot') d bc yc hu wc := fun d bc yc hu wc => by
          unfold realRecvData effWire; simp only [hB s' ot', hY s' ot', hU s' ot', hZ s' ot']
        have hRPh : (sim.setABit sender otId rIdx β v).simRecv s' ot' = sim.simRecv s' ot' := rfl
        rw [hRPh]
        cases sim.simRecv s' ot' with
        | idle => cases (ideal.otSlots s' ot').recvSub <;> simp [hD, τ']
        | _ => simp [hD, τ'])
    (fun p => realBank_setABit_eq hot hrIdx hnone p)
    (fun _ _ => rfl)
    (fun dir sid => by
      unfold realFotEntry
      have hF : (sim.setABit sender otId rIdx β v).simFOT dir sid = sim.simFOT dir sid := rfl
      rw [hF]
      cases sim.simFOT dir sid with
      | none => rfl
      | some st =>
        simp only [Option.map_some, Option.some.injEq]
        by_cases hRng : (decide (sid.otId < oc) && decide (sid.block < majWidth κ) &&
            decide (sid.idx < privRep κ)) = true
        · simp only [hRng, ↓reduceIte]; congr 1
          · by_cases hd : dir ∈ C
            · simp [hd]
            · simp only [hd, ↓reduceIte, effA_setABit_eq hot hrIdx hnone]
          · by_cases hr : (1 - dir) ∈ C
            · simp [hr]
            · simp only [hr, ↓reduceIte, hB dir sid.otId]
              rfl
        · simp only [hRng, Bool.false_eq_true, ↓reduceIte])

/-- On any corrupt-receiver `fot` branch already chosen by `1 - dir ∈ C`, pivot solving never
alters `effA` relative to `rawA`. -/
private theorem effA_eq_rawA_of_corruptRecv_choice {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {dir : Fin 2} (hdir : dir ∉ C)
    (hCorR : (1 - dir) ∈ C) {otId j k : ℕ} (hot : otId < otCap κ) (hj : j < majWidth κ)
    (hk : k < privRep κ) {side β : Bool}
    (hRC : ((sim.simFOT dir ⟨otId, j, k, side⟩).getD {}).receiverChoice = some β)
    (t : SlotTape κ) :
    effA C (cap κ) κ dir otId sim ideal (track dir otId) t (rotIdx κ j k side) β =
      rawA sim κ dir otId t (rotIdx κ j k side) β := by
  have hContrad : ∀ (hPast : 1 < (track dir otId).sOpenedAlign ∨ (track dir otId).sOpenedE = true),
      (side == trSurv κ (track dir otId) j k && pivOf C dir (track dir otId) j == some k &&
        if (1 - dir) ∈ C then
          ((track dir otId).sDelta (pairIdx κ j k) ^^ β) ==
            !((sim.simHCom.hcom.bank (1 - dir)).bits (uSlot (cap κ) κ otId)).getD false
        else true) = true → False := fun hPast hCond => by
    simp only [Bool.and_eq_true, beq_iff_eq, hCorR, ↓reduceIte, pivOf] at hCond
    obtain ⟨⟨hSide, hPiv⟩, hBr⟩ := hCond
    have hS := hInv.senderSlot dir hdir otId hot
    obtain ⟨_, _, hSafe⟩ := hS.pivotValid hCorR j hj k hPiv
    simp only [recvSideSafe, beq_iff_eq, ← hSide, hRC, Option.some.injEq] at hSafe
    have hOp := hS.corruptRecvDeltaOpened hCorR hPast (pairIdx κ j k) (pairIdx_lt hj hk)
    have hdiv : pairIdx κ j k / privRep κ = j := congrArg Prod.fst (decodePair_pairIdx hk)
    have hmod : pairIdx κ j k % privRep κ = k := congrArg Prod.snd (decodePair_pairIdx hk)
    dsimp only [decodePair] at hOp; rw [hdiv, hmod, ← hSide] at hOp
    have hXor := ((hInv.bankRel (1 - dir)).corruptOpenedXor hCorR _ _ hOp).2
    simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hXor
    rw [hXor, hSafe] at hBr
    generalize ((sim.simHCom.hcom.bank (1 - dir)).bits
      (bSlot (cap κ) κ otId j k side)).getD false = bB at hBr
    generalize ((sim.simHCom.hcom.bank (1 - dir)).bits
      (uSlot (cap κ) κ otId)).getD false = bU at hBr
    cases bB <;> cases bU <;> simp at hBr
  unfold effA; rw [decodeRot_rotIdx hk side]; dsimp only
  by_cases hCond : (side == trSurv κ (track dir otId) j k &&
      pivOf C dir (track dir otId) j == some k &&
      if (1 - dir) ∈ C then
        ((track dir otId).sDelta (pairIdx κ j k) ^^ β) ==
          !((sim.simHCom.hcom.bank (1 - dir)).bits (uSlot (cap κ) κ otId)).getD false
      else true) = true
  · simp only [hCond, ↓reduceIte]
    by_cases hJ0 : j = 0
    · simp only [hJ0, ↓reduceIte]
      by_cases hE : (track dir otId).sOpenedE = true
      · exact (hContrad (Or.inr hE) hCond).elim
      · simp only [hE, Bool.false_eq_true, ↓reduceIte]
    · simp only [hJ0, ↓reduceIte]
      by_cases hAl : j < (track dir otId).sOpenedAlign
      · exact (hContrad (Or.inl (by omega)) hCond).elim
      · simp only [hAl, ↓reduceIte]
  · simp only [hCond, Bool.false_eq_true, ↓reduceIte]

end Cslib.Crypto.Protocols.UC
