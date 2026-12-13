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

/-!
# Invariant Preservation: Frame Helpers and `fComOT` Synchronization Lemmas

This internal proof-support module establishes reusable monotonicity and congruence lemmas for
`BankRel`, `FotRel`, `SenderSlotInv`, `RecvSlotInv`, `setABit`, and `realBank`, proves preservation
under the four `fComOT` synchronization helpers (`simSyncCommit`, `simSyncOpen`, `simSyncAnd`,
`simSyncOT`), and proves `midInv_step_inr_inl` for corrupt top-level party queries.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Elementary `Fin 2`, arithmetic, `routedPure`, `HComState`, and effective-bit helpers -/

private theorem fin2_sub_self (p : Fin 2) : 1 - (1 - p) = p := by fin_cases p <;> rfl

private theorem setABit_ne (sim : ComOTSimState) (s s' : Fin 2) (ot ot' r r' : ℕ)
    (b b' v : Bool) (hne : s' ≠ s ∨ ot' ≠ ot ∨ r' ≠ r ∨ b' ≠ b) :
    (sim.setABit s ot r b v).simABits s' ot' r' b' = sim.simABits s' ot' r' b' := by
  dsimp only [ComOTSimState.setABit]
  by_cases hso : s' = s ∧ ot' = ot
  · obtain ⟨rfl, rfl⟩ := hso
    rw [Function.update_self, Function.update_self]
    exact update₂_of_ne (sim.simABits s' ot') r r' b b' (some v) (by tauto)
  · exact congrFun (congrFun (update₂_of_ne sim.simABits s s' ot ot' _ (not_and_or.mp hso)) r') b'

private theorem numPairs_pos (κ : ℕ) : 0 < numPairs κ :=
  Nat.mul_pos (by unfold majWidth; omega) (privRep_pos κ)

private theorem numRots_pos (κ : ℕ) : 0 < numRots κ :=
  Nat.mul_pos (by decide) (numPairs_pos κ)

private theorem allCommitted_and_xorBits_of_bits_ext {b₁ b₂ : HComState}
    (hext : ∀ id, (b₁.bits id).isSome = true → b₂.bits id = b₁.bits id)
    {ids : List ℕ} (hall : b₁.allCommitted ids = true) :
    b₂.allCommitted ids = true ∧ xorBits b₂.bits ids = xorBits b₁.bits ids := by
  have hall' : ∀ id ∈ ids, (b₁.bits id).isSome = true := by
    simpa [HComState.allCommitted] using hall
  clear hall
  refine ⟨?_, ?_⟩
  · simp only [HComState.allCommitted, List.all_eq_true]
    intro id hid; rw [hext id (hall' id hid)]; exact hall' id hid
  · have hfold : ∀ init, ids.foldl (fun acc id => acc ^^ (b₂.bits id).getD false) init =
        ids.foldl (fun acc id => acc ^^ (b₁.bits id).getD false) init := by
      induction ids with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro init; simp only [List.foldl_cons, hext x (hall' x (List.mem_cons_self ..))]
        exact ih (fun y hy => hall' y (List.mem_cons_of_mem x hy)) _
    exact hfold false

private theorem realOpenedXor_of_bits_ext {b₁ b₂ : HComState}
    (h1 : ∀ ids v, b₁.opened ids = some v → b₁.allCommitted ids = true ∧ v = xorBits b₁.bits ids)
    (hext : ∀ id, (b₁.bits id).isSome = true → b₂.bits id = b₁.bits id)
    (hopen : ∀ ids v, b₂.opened ids = some v →
      b₁.opened ids = some v ∨ (b₂.allCommitted ids = true ∧ v = xorBits b₂.bits ids))
    (ids : List ℕ) (v : Bool) (hv : b₂.opened ids = some v) :
    b₂.allCommitted ids = true ∧ v = xorBits b₂.bits ids := by
  rcases hopen ids v hv with hOld | hNew
  · obtain ⟨ha, hx⟩ := h1 ids v hOld
    obtain ⟨ha2, hx2⟩ := allCommitted_and_xorBits_of_bits_ext hext ha
    exact ⟨ha2, hx.trans hx2.symm⟩
  · exact hNew

private theorem sOpenedCoin_le {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2} {ot : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim ideal track) :
    (track s ot).sOpenedCoin ≤ numPairs κ := by
  have hEq := hS.sOpenedCoinEq; have hBd := hS.idxBounds
  cases hph : sim.simSender s ot <;> simp only [hph] at hEq hBd <;> omega

private theorem sOpenedAlign_le {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2} {ot : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim ideal track) :
    (track s ot).sOpenedAlign ≤ majWidth κ := by
  have hEq := hS.sOpenedAlignEq; have hBd := hS.idxBounds
  have hM : 1 ≤ majWidth κ := by unfold majWidth; omega
  cases hph : sim.simSender s ot <;> simp only [hph] at hEq hBd <;> omega

private theorem rCoinSent_le {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2} {ot : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hR : RecvSlotInv C c oc κ s ot sim ideal track) :
    (track s ot).rCoinSent ≤ numPairs κ := by
  have hEq := hR.rCoinSentEq; have hBd := hR.idxBounds
  cases hph : sim.simRecv s ot <;> simp only [hph] at hEq hBd <;> omega

private theorem effA_eq_rawA_of_before_align {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {tr : SlotTrack} {t : SlotTape κ}
    (hAl : tr.sOpenedAlign ≤ 1) (hE : tr.sOpenedE = false) (rIdx : ℕ) (β : Bool) :
    effA C c κ sender otId sim ideal tr t rIdx β = rawA sim κ sender otId t rIdx β := by
  unfold effA
  cases decodeRot κ rIdx with
  | mk j k side =>
    dsimp only
    split_ifs <;> first | rfl | omega | (exfalso; simp_all)

private theorem corruptRecv_uSlot_isSome {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    (hr : (1 - sender) ∈ C) {otId : ℕ} (hot : otId < otCap κ)
    (hPast : 1 < (track sender otId).sOpenedAlign ∨ (track sender otId).sOpenedE = true) :
    ((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).isSome = true := by
  have hS := hInv.senderSlot sender hs otId hot
  have hop := hS.corruptRecvDeltaOpened hr hPast 0 (numPairs_pos κ)
  have hall := ((hInv.bankRel (1 - sender)).corruptOpenedXor hr _ _ hop).1
  simp only [HComState.allCommitted, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at hall
  exact hall.2

private theorem effA_congr {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2} {otId : ℕ}
    {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState}
    {tr₁ tr₂ : SlotTrack} {t : SlotTape κ}
    (hAB : sim₁.simABits sender otId = sim₂.simABits sender otId)
    (hU : (1 < tr₁.sOpenedAlign ∨ tr₁.sOpenedE = true) →
      (sim₁.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId) =
        (sim₂.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId))
    (hT : tr₁.sOpenedE = true →
      ∀ br, targetE sender otId ideal₁ tr₁ br = targetE sender otId ideal₂ tr₂ br)
    (hTr : tr₁ = tr₂) (rIdx : ℕ) (β : Bool) :
    effA C c κ sender otId sim₁ ideal₁ tr₁ t rIdx β =
      effA C c κ sender otId sim₂ ideal₂ tr₂ t rIdx β := by
  subst hTr
  have hraw : ∀ r b, rawA sim₁ κ sender otId t r b = rawA sim₂ κ sender otId t r b := fun r b => by
    unfold rawA; rw [hAB]
  by_cases hPast : 1 < tr₁.sOpenedAlign ∨ tr₁.sOpenedE = true
  · have hbo : ∀ j br, blockOthers C κ sender otId sim₁ tr₁ t j br =
        blockOthers C κ sender otId sim₂ tr₁ t j br := fun j br =>
      xorRange_congr fun k _ => by split_ifs <;> [rfl; exact hraw _ _]
    have hb0 : ∀ br, block0Val C κ sender otId sim₁ ideal₁ tr₁ t br =
        block0Val C κ sender otId sim₂ ideal₂ tr₁ t br := fun br => by
      unfold block0Val; dsimp only; split_ifs with hE
      · exact hT hE br
      · rw [hbo 0 br]; congr 1
        cases pivOf C sender tr₁ 0 with
        | none => rfl
        | some k0 => exact hraw _ _
    unfold effA
    cases decodeRot κ rIdx with
    | mk j k side =>
      dsimp only
      rw [hU hPast]
      split_ifs <;> first | exact hraw _ _ | (rw [hT ‹_›, hbo 0]) | (rw [hb0, hbo])
  · push Not at hPast
    have hE : tr₁.sOpenedE = false := Bool.eq_false_iff.mpr hPast.2
    rw [effA_eq_rawA_of_before_align hPast.1 hE, effA_eq_rawA_of_before_align hPast.1 hE]
    exact hraw rIdx β

private theorem effScratchBit_congr {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState}
    {track₁ track₂ : MidTrack} {τ : FullTape oc κ} {p : Fin 2} (hp : p ∉ C) {id : ℕ}
    (hA : ∀ s' ∉ C, ∀ r b,
      effA C c κ s' (slotOTId c κ id) sim₁ ideal₁ (track₁ s' (slotOTId c κ id))
          (getSlotTape τ s' (slotOTId c κ id)) r b =
        effA C c κ s' (slotOTId c κ id) sim₂ ideal₂ (track₂ s' (slotOTId c κ id))
          (getSlotTape τ s' (slotOTId c κ id)) r b)
    (hFOT : ∀ sid, (1 - p) ∈ C → sid.otId = slotOTId c κ id →
      ((sim₁.simFOT (1 - p) sid).getD {}).senderMsgs =
        ((sim₂.simFOT (1 - p) sid).getD {}).senderMsgs)
    (hTr : ∀ s', track₁ s' (slotOTId c κ id) = track₂ s' (slotOTId c κ id))
    (hId : idealChoiceBit (1 - p) (slotOTId c κ id) ideal₁ =
      idealChoiceBit (1 - p) (slotOTId c κ id) ideal₂) :
    effScratchBit C c oc κ sim₁ ideal₁ track₁ τ p id =
      effScratchBit C c oc κ sim₂ ideal₂ track₂ τ p id := by
  set ot := slotOTId c κ id
  have hU : effU (1 - p) ot ideal₁ (track₁ (1 - p) ot) (getSlotTape τ (1 - p) ot) =
      effU (1 - p) ot ideal₂ (track₂ (1 - p) ot) (getSlotTape τ (1 - p) ot) := by
    unfold effU
    rw [hTr (1 - p), hId]
  have hB : ∀ r, effB C κ (1 - p) ot ideal₁ (track₁ (1 - p) ot) (getSlotTape τ (1 - p) ot) r =
      effB C κ (1 - p) ot ideal₂ (track₂ (1 - p) ot) (getSlotTape τ (1 - p) ot) r := fun r => by
    unfold effB
    dsimp only
    rw [hU, hTr (1 - p)]
  have hY : ∀ r,
      effY C c κ (1 - p) ot sim₁ ideal₁ (track₁ (1 - p) ot) (getSlotTape τ (1 - p) ot) r =
        effY C c κ (1 - p) ot sim₂ ideal₂ (track₂ (1 - p) ot) (getSlotTape τ (1 - p) ot) r :=
    fun r => by
      unfold effY
      dsimp only
      rw [hB r]
      split_ifs with hs
      · rw [hFOT _ hs rfl]
      · exact hA (1 - p) hs r _
  have hZ : ∀ j,
      effZ C c κ (1 - p) ot sim₁ ideal₁ (track₁ (1 - p) ot) (getSlotTape τ (1 - p) ot) j =
        effZ C c κ (1 - p) ot sim₂ ideal₂ (track₂ (1 - p) ot) (getSlotTape τ (1 - p) ot) j :=
    fun j => by
      unfold effZ effBlockY
      dsimp only
      by_cases hj : j < majWidth κ
      · simp only [hj, ↓reduceIte]
        rw [xorRange_congr fun k _ => hY _, hU, hTr (1 - p)]
      · simp only [hj, ↓reduceIte]
  unfold effScratchBit effScratchOff
  dsimp only
  split_ifs
  · exact hA p hp _ _
  · unfold effCS
    rw [hTr p]
  · exact hB _
  · exact hY _
  · exact hU
  · exact hZ _
  · unfold effWire
    have hz : effZ C c κ (1 - p) ot sim₁ ideal₁ (track₁ (1 - p) ot) (getSlotTape τ (1 - p) ot) =
        effZ C c κ (1 - p) ot sim₂ ideal₂ (track₂ (1 - p) ot) (getSlotTape τ (1 - p) ot) :=
      funext hZ
    rw [hz]

/-! ### `setABit` tape equivalence (reused by `fotSub`, `coinOpen`, and Hop 1) -/

private theorem rawA_setABit_eq {oc κ : ℕ} {sender : Fin 2} {otId rIdx : ℕ} {β v : Bool}
    {sim : ComOTSimState} {τ : FullTape oc κ} (hot : otId < oc) (hrIdx : rIdx < numRots κ)
    (hnone : sim.simABits sender otId rIdx β = none) (rIdx' : ℕ) (β' : Bool) :
    rawA (sim.setABit sender otId rIdx β v) κ sender otId (getSlotTape τ sender otId) rIdx' β' =
      rawA sim κ sender otId
        (getSlotTape ((lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v) sender otId)
        rIdx' β' := by
  have hgt : getSlotTape ((lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v) sender otId =
      { getSlotTape τ sender otId with
        a := Function.update (getSlotTape τ sender otId).a ⟨rIdx, hrIdx⟩
          (Function.update ((getSlotTape τ sender otId).a ⟨rIdx, hrIdx⟩) β v) } := by
    simp [lensA, getSlotTape, hot, updateSlotTape_self]
  unfold rawA ComOTSimState.setABit
  by_cases h1 : rIdx' = rIdx ∧ β' = β
  · rcases h1 with ⟨rfl, rfl⟩; simp [hnone, hrIdx, hgt]
  · have hneq : (Function.update sim.simABits sender
        (Function.update (sim.simABits sender) otId
          (Function.update (sim.simABits sender otId) rIdx
            (Function.update (sim.simABits sender otId rIdx) β (some v)))))
        sender otId rIdx' β' = sim.simABits sender otId rIdx' β' := by
      rw [Function.update_self, Function.update_self]
      by_cases hr' : rIdx' = rIdx
      · subst hr'
        rw [Function.update_self, Function.update_of_ne (fun hb => h1 ⟨rfl, hb⟩)]
      · rw [Function.update_of_ne hr']
    dsimp only; rw [hneq, hgt]
    cases sim.simABits sender otId rIdx' β' with
    | some _ => rfl
    | none =>
      by_cases hlt : rIdx' < numRots κ
      · simp only [hlt, ↓reduceDIte]
        by_cases hr' : rIdx' = rIdx
        · subst hr'; simp [Function.update_of_ne (fun hb => h1 ⟨rfl, hb⟩)]
        · have hfin : (⟨rIdx', hlt⟩ : Fin (numRots κ)) ≠ ⟨rIdx, hrIdx⟩ :=
            fun h => hr' (congrArg Fin.val h)
          simp [Function.update_of_ne hfin]
      · simp [hlt]

private theorem effA_setABit_eq {C : Finset (Fin 2)} {c oc κ : ℕ} {sender s' : Fin 2}
    {otId ot' rIdx : ℕ} {β v : Bool} {sim : ComOTSimState} {ideal : ComOTState}
    {tr : SlotTrack} {τ : FullTape oc κ} (hot : otId < oc) (hrIdx : rIdx < numRots κ)
    (hnone : sim.simABits sender otId rIdx β = none) (rIdx' : ℕ) (β' : Bool) :
    effA C c κ s' ot' (sim.setABit sender otId rIdx β v) ideal tr (getSlotTape τ s' ot') rIdx' β' =
      effA C c κ s' ot' sim ideal tr
        (getSlotTape ((lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v) s' ot') rIdx' β' := by
  have hraw : ∀ r b, rawA (sim.setABit sender otId rIdx β v) κ s' ot' (getSlotTape τ s' ot') r b =
      rawA sim κ s' ot'
        (getSlotTape ((lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v) s' ot') r b := by
    intro r b
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩
      exact rawA_setABit_eq hot hrIdx hnone r b
    · have hne : s' ≠ sender ∨ ot' ≠ otId := by tauto
      have hl : getSlotTape ((lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v) s' ot' =
          getSlotTape τ s' ot' := by
        dsimp only [lensA]
        exact getSlotTape_update_of_ne τ (by simpa using hne) _
      rw [hl]
      unfold rawA ComOTSimState.setABit
      dsimp only
      rw [update₂_of_ne sim.simABits sender s' otId ot' _ hne]
  have hbo : ∀ j br, blockOthers C κ s' ot' (sim.setABit sender otId rIdx β v) tr
        (getSlotTape τ s' ot') j br =
      blockOthers C κ s' ot' sim tr
        (getSlotTape ((lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v) s' ot') j br :=
    fun j br => xorRange_congr fun k _ => by split_ifs <;> [rfl; exact hraw _ _]
  have hb0 : ∀ br, block0Val C κ s' ot' (sim.setABit sender otId rIdx β v) ideal tr
        (getSlotTape τ s' ot') br =
      block0Val C κ s' ot' sim ideal tr
        (getSlotTape ((lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v) s' ot') br := by
    intro br
    unfold block0Val
    dsimp only
    split_ifs
    · rfl
    · rw [hbo 0 br]
      congr 1
      cases pivOf C s' tr 0 with
      | none => rfl
      | some k0 => exact hraw _ _
  unfold effA
  cases decodeRot κ rIdx' with
  | mk j k side =>
    dsimp only
    have hbank : (sim.setABit sender otId rIdx β v).simHCom = sim.simHCom := rfl
    simp only [hbank]
    split_ifs <;> first | exact hraw _ _ | rw [hbo 0] | rw [hb0, hbo]

private theorem realBank_setABit_eq {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId rIdx : ℕ} {β v : Bool} {sim : ComOTSimState} {ideal : ComOTState}
    {track : MidTrack} {τ : FullTape oc κ} (hot : otId < oc) (hrIdx : rIdx < numRots κ)
    (hnone : sim.simABits sender otId rIdx β = none) (p : Fin 2) :
    realBank C c oc κ (sim.setABit sender otId rIdx β v) ideal track τ p =
      realBank C c oc κ sim ideal track
        ((lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v) p := by
  let τ' := (lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v
  have hSameOther : ∀ s' ot',
      (getSlotTape τ s' ot').cS = (getSlotTape τ' s' ot').cS ∧
      (getSlotTape τ s' ot').b = (getSlotTape τ' s' ot').b ∧
      (getSlotTape τ s' ot').u = (getSlotTape τ' s' ot').u := by
    intro s' ot'
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩
      simp [τ', lensA, getSlotTape, hot, updateSlotTape_self]
    · have hl : getSlotTape τ' s' ot' = getSlotTape τ s' ot' := by
        dsimp only [τ', lensA]
        exact getSlotTape_update_of_ne τ (by tauto) _
      rw [hl]
      exact ⟨rfl, rfl, rfl⟩
  have hU : ∀ s' ot', effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') =
      effU s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') := fun s' ot' => by
    unfold effU
    rw [(hSameOther s' ot').2.2]
  have hB : ∀ s' ot' r, effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r =
      effB C κ s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') r := fun s' ot' r => by
    unfold effB
    dsimp only
    rw [hU, (hSameOther s' ot').2.1]
  have hY : ∀ s' ot' r,
      effY C c κ s' ot' (sim.setABit sender otId rIdx β v) ideal (track s' ot')
          (getSlotTape τ s' ot') r =
        effY C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r := fun s' ot' r => by
    unfold effY
    dsimp only
    rw [hB]
    split_ifs
    · rfl
    · exact effA_setABit_eq hot hrIdx hnone r _
  have hZ : ∀ s' ot' j,
      effZ C c κ s' ot' (sim.setABit sender otId rIdx β v) ideal (track s' ot')
          (getSlotTape τ s' ot') j =
        effZ C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') j := fun s' ot' j => by
    unfold effZ effBlockY
    dsimp only
    by_cases hj : j < majWidth κ
    · simp only [hj, ↓reduceIte]
      rw [xorRange_congr fun k _ => hY s' ot' _, hU]
    · simp only [hj, ↓reduceIte]
  unfold realBank
  by_cases hp : p ∈ C
  · simp [hp, ComOTSimState.setABit]
  · have hbank : (sim.setABit sender otId rIdx β v).simHCom = sim.simHCom := rfl
    simp only [hp, ↓reduceIte, hbank, HComState.mk.injEq, true_and, and_true]
    funext id
    by_cases hlt : id < c
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      congr 2
      unfold effScratchBit effScratchOff
      dsimp only
      split_ifs
      · exact effA_setABit_eq hot hrIdx hnone _ _
      · unfold effCS
        rw [(hSameOther _ _).1]
      · exact hB ..
      · exact hY ..
      · exact hU ..
      · exact hZ ..
      · unfold effWire
        have hz : effZ C c κ (1 - p) (slotOTId c κ id) (sim.setABit sender otId rIdx β v) ideal
              (track (1 - p) (slotOTId c κ id)) (getSlotTape τ (1 - p) (slotOTId c κ id)) =
            effZ C c κ (1 - p) (slotOTId c κ id) sim ideal
              (track (1 - p) (slotOTId c κ id)) (getSlotTape τ' (1 - p) (slotOTId c κ id)) :=
          funext (hZ _ _)
        rw [hz]

/-! ### Reusable monotonicity / congruence frame lemmas for `GoodInv` components -/

private theorem BankRel.congr {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState}
    (hb : BankRel C c oc κ p sim₁ ideal₁)
    (hSimB : sim₂.simHCom.hcom.bank p = sim₁.simHCom.hcom.bank p)
    (hIdB : ideal₂.hcomAnd.hcom.bank p = ideal₁.hcomAnd.hcom.bank p)
    (hSimA : sim₂.simHCom.andSlots p = sim₁.simHCom.andSlots p)
    (hIdA : ideal₂.hcomAnd.andSlots p = ideal₁.hcomAnd.andSlots p)
    (hS : sim₂.simSender p = sim₁.simSender p)
    (hR : sim₂.simRecv (1 - p) = sim₁.simRecv (1 - p)) :
    BankRel C c oc κ p sim₂ ideal₂ where
  simCap := by simpa only [hSimB] using hb.simCap
  idealCap := by simpa only [hIdB] using hb.idealCap
  abortedEq := by simpa only [hSimB, hIdB] using hb.abortedEq
  comDelUser id hid := by simpa only [hSimB, hIdB] using hb.comDelUser id hid
  openDelUser ids hids := by simpa only [hSimB, hIdB] using hb.openDelUser ids hids
  simBitsLt id h := by
    rw [hSimB] at h
    exact hb.simBitsLt id h
  idealBitsLt id h := by
    rw [hIdB] at h
    exact hb.idealBitsLt id h
  comDelBits id h := by
    rw [hSimB] at h ⊢
    exact hb.comDelBits id h
  openDelOpened ids h := by
    rw [hSimB] at h ⊢
    exact hb.openDelOpened ids h
  idealComDelBits id h := by
    rw [hIdB] at h ⊢
    exact hb.idealComDelBits id h
  idealOpenDelOpened ids h := by
    rw [hIdB] at h ⊢
    exact hb.idealOpenDelOpened ids h
  idealOpenedXor ids v h := by
    rw [hIdB] at h ⊢
    exact hb.idealOpenedXor ids v h
  corruptBits hC id hid := by simpa only [hSimB, hIdB] using hb.corruptBits hC id hid
  corruptOpened hC ids hids := by simpa only [hSimB, hIdB] using hb.corruptOpened hC ids hids
  corruptOpenedXor hC ids v h := by
    rw [hSimB] at h ⊢
    exact hb.corruptOpenedXor hC ids v h
  corruptAndHolds hC idD idA idB h := by
    rw [hSimA] at h
    simpa only [HComAndState.andHolds, hSimB] using hb.corruptAndHolds hC idD idA idB h
  corruptAndUser hC idD hid := by simpa only [hSimA, hIdA] using hb.corruptAndUser hC idD hid
  honestBitsSub hNC id hid h := by
    rw [hSimB] at h
    rw [hIdB]
    exact hb.honestBitsSub hNC id hid h
  honestOpenedSub hNC ids v hids h := by
    rw [hSimB] at h
    rw [hIdB]
    exact hb.honestOpenedSub hNC ids v hids h
  honestAndUser hNC idD hid := by simpa only [hSimA, hIdA] using hb.honestAndUser hNC idD hid
  honestScratchBits hNC id hge hlt exp hexp := by
    rw [hSimB]
    have hS' := congrFun hS (slotOTId c κ id)
    have hR' := congrFun hR (slotOTId c κ id)
    rw [hS', hR'] at hexp
    exact hb.honestScratchBits hNC id hge hlt exp hexp

private theorem FotRel.congr_hcom {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim₁ sim₂ : ComOTSimState} {track : MidTrack} (hf : FotRel C c oc κ sim₁ track)
    (hFOT : sim₂.simFOT = sim₁.simFOT) (hAB : sim₂.simABits = sim₁.simABits)
    (hS : sim₂.simSender = sim₁.simSender) (hR : sim₂.simRecv = sim₁.simRecv)
    (hHCom : sim₂.simHCom.hcom = sim₁.simHCom.hcom) :
    FotRel C c oc κ sim₂ track where
  delNotAborted dir sid := by rw [hFOT]; exact hf.delNotAborted dir sid
  delHasBoth dir sid := by rw [hFOT]; exact hf.delHasBoth dir sid
  honestSenderInRange dir hd sid h1 h2 h3 := by
    rw [hFOT, hS]; exact hf.honestSenderInRange dir hd sid h1 h2 h3
  honestSenderOutOfRange dir hd sid := by rw [hFOT]; exact hf.honestSenderOutOfRange dir hd sid
  honestRecvInRange dir hd sid h1 h2 h3 := by
    rw [hFOT, hR]; exact hf.honestRecvInRange dir hd sid h1 h2 h3
  honestRecvOutOfRange dir hd sid := by rw [hFOT]; exact hf.honestRecvOutOfRange dir hd sid
  corruptRecvDeliveredABit dir hd hC sid h1 h2 h3 := by
    rw [hFOT, hAB]; exact hf.corruptRecvDeliveredABit dir hd hC sid h1 h2 h3
  simABitsKnown dir hd ot hot j hj k hk side β := by
    rw [hFOT, hAB, hHCom]; exact hf.simABitsKnown dir hd ot hot j hj k hk side β

private theorem simBlockABranch_of_bits_ext {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2} {ot : ℕ}
    {sim₁ sim₂ : ComOTSimState} {ideal₁ : ComOTState} {track₁ : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim₁ ideal₁ track₁) (hC : (1 - s) ∈ C)
    (hAB : sim₂.simABits s ot = sim₁.simABits s ot)
    (hRB_bits : ∀ id, ((sim₁.simHCom.hcom.bank (1 - s)).bits id).isSome = true →
      (sim₂.simHCom.hcom.bank (1 - s)).bits id = (sim₁.simHCom.hcom.bank (1 - s)).bits id)
    (d : SimSenderData) (j : ℕ) (hj : j < majWidth κ)
    (hStage : (3 ≤ (sim₁.simSender s ot).stage ∧ sim₁.simSender s ot ≠ .aborted) ∨
      0 < (track₁ s ot).sOpenedCoin) :
    simBlockABranch c κ s ot j d sim₂ = simBlockABranch c κ s ot j d sim₁ := by
  unfold simBlockABranch
  refine xorRange_congr fun k hk => ?_
  dsimp only
  have hCond : (match sim₁.simSender s ot with
      | .waitRecvRot _ idx => rotIdx κ j k (survSide κ d.cSBits d.cRBits j k) < idx
      | ph => 3 ≤ ph.stage ∧ ph ≠ .aborted) ∨ 0 < (track₁ s ot).sOpenedCoin := by
    rcases hStage with ⟨h3, hne⟩ | hpos
    · left; cases hph : sim₁.simSender s ot with
      | waitRecvRot _ _ => simp [hph, SimSenderPhase.stage] at h3
      | _ => rw [hph] at h3 hne; exact ⟨h3, hne⟩
    · exact Or.inr hpos
  have hbSome := (hS.afterWaitRecvRot hC j hj k hk (survSide κ d.cSBits d.cRBits j k) hCond).1
  rw [hRB_bits _ hbSome, hAB]

private theorem SenderSlotInv.of_bank_monotone_corrupt {C : Finset (Fin 2)} {c oc κ : ℕ}
    {s : Fin 2} {ot : ℕ} {sim₁ sim₂ : ComOTSimState} {ideal₁ : ComOTState} {track₁ : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim₁ ideal₁ track₁)
    (hAB : sim₂.simABits s ot = sim₁.simABits s ot)
    (hRB_bits : ∀ id, ((sim₁.simHCom.hcom.bank (1 - s)).bits id).isSome = true →
      (sim₂.simHCom.hcom.bank (1 - s)).bits id = (sim₁.simHCom.hcom.bank (1 - s)).bits id)
    (hC : (1 - s) ∈ C) (pIdx : ℕ) (hpIdx : pIdx < (track₁ s ot).sOpenedCoin) :
    let tr := track₁ s ot
    let (j, k) := decodePair κ pIdx
    let aud := tr.sCS pIdx ^^ tr.sCR pIdx
    let surv := !aud
    let rBank := sim₂.simHCom.hcom.bank (1 - s)
    let bAud := (rBank.bits (bSlot c κ ot j k aud)).getD false
    let yAud := (rBank.bits (ySlot c κ ot j k aud)).getD false
    let bSurv := (rBank.bits (bSlot c κ ot j k surv)).getD false
    let ySurv := (rBank.bits (ySlot c κ ot j k surv)).getD false
    (sim₂.simABits s ot (rotIdx κ j k aud) false).isSome = true ∧
    (sim₂.simABits s ot (rotIdx κ j k aud) true).isSome = true ∧
    (sim₂.simABits s ot (rotIdx κ j k surv) bSurv).isSome = true ∧
    (tr.rFailedAny = false → sim₂.simABits s ot (rotIdx κ j k aud) bAud = some yAud) ∧
    (tr.rBadBlock j = false → sim₂.simABits s ot (rotIdx κ j k surv) bSurv = some ySurv) := by
  have hCoin : 0 < (track₁ s ot).sOpenedCoin := by omega
  have hdec := decodePair_lt (lt_of_lt_of_le hpIdx (sOpenedCoin_le hS))
  have hbA := (hS.afterWaitRecvRot hC _ hdec.1 _ hdec.2
    ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx) (Or.inr hCoin)).1
  have hyA := (hS.afterWaitRecvRot hC _ hdec.1 _ hdec.2
    ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx) (Or.inr hCoin)).2
  have hbS := (hS.afterWaitRecvRot hC _ hdec.1 _ hdec.2
    (!((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx)) (Or.inr hCoin)).1
  have hyS := (hS.afterWaitRecvRot hC _ hdec.1 _ hdec.2
    (!((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx)) (Or.inr hCoin)).2
  dsimp only [decodePair] at hbA hyA hbS hyS ⊢
  simpa only [hAB, hRB_bits _ hbA, hRB_bits _ hyA, hRB_bits _ hbS, hRB_bits _ hyS] using
    hS.corruptRecvCoinOpenTrack hC pIdx hpIdx

private theorem SenderSlotInv.of_bank_monotone_wf {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2}
    {ot : ℕ} {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState} {track₁ : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim₁ ideal₁ track₁)
    (hAB : sim₂.simABits s ot = sim₁.simABits s ot)
    (hIdOT : ideal₂.otSlots s ot = ideal₁.otSlots s ot)
    (hIdRB : ∀ id, ((ideal₁.hcomAnd.hcom.bank (1 - s)).bits id).isSome = true →
      (ideal₂.hcomAnd.hcom.bank (1 - s)).bits id = (ideal₁.hcomAnd.hcom.bank (1 - s)).bits id)
    (hRB_bits : ∀ id, ((sim₁.simHCom.hcom.bank (1 - s)).bits id).isSome = true →
      (sim₂.simHCom.hcom.bank (1 - s)).bits id = (sim₁.simHCom.hcom.bank (1 - s)).bits id)
    (hRB_open_cor : (1 - s) ∈ C → ∀ ids v, ids.all (· < c) = false →
      (sim₁.simHCom.hcom.bank (1 - s)).opened ids = some v →
      (sim₂.simHCom.hcom.bank (1 - s)).opened ids = some v)
    (hRB_open_hon : (1 - s) ∉ C → ∀ ids, ids.all (· < c) = false →
      (sim₂.simHCom.hcom.bank (1 - s)).opened ids = (sim₁.simHCom.hcom.bank (1 - s)).opened ids)
    (d : SimSenderData) (slotC : ℕ) (e0 e1 : Bool)
    (hph : sim₁.simSender s ot = .waitFinal d slotC e0 e1) :
    let tr := track₁ s ot
    let r := 1 - s
    let rBank := sim₂.simHCom.hcom.bank r
    tr.sE0 = e0 ∧ tr.sE1 = e1 ∧ rBank.opened (dOpenList c κ ot slotC) = some tr.sDBit ∧
    (r ∈ C → (ideal₂.otSlots s ot).recvSub = some ⟨slotC, d.slotOut⟩ ∧
      (ideal₂.otSlots s ot).recvDelivered = true ∧
      ∃ z, (ideal₂.otSlots s ot).outputBit = some z ∧ (rBank.bits slotC).isSome = true ∧
        (if (rBank.bits slotC).getD false then e1 else e0) =
          (simBlockABranch c κ s ot 0 d sim₂ ^^ z)) ∧
    (r ∉ C → (ideal₂.otSlots s ot).recvSub = some ⟨slotC, d.slotOut⟩ ∧
      (rBank.opened (finalCheckList c κ ot d.slotOut slotC e0 e1) = some e0 →
        (ideal₂.otSlots s ot).recvDelivered = true ∧
        ∃ z, (ideal₂.otSlots s ot).outputBit = some z ∧
          (ideal₂.hcomAnd.hcom.bank r).bits d.slotOut = some z)) := by
  rw [hIdOT]
  obtain ⟨he0, he1, hdOp, hCor, hHon⟩ := hS.waitFinalMatch d slotC e0 e1 hph
  have hOp : (sim₂.simHCom.hcom.bank (1 - s)).opened (dOpenList c κ ot slotC) =
      some (track₁ s ot).sDBit := by
    by_cases hC : (1 - s) ∈ C
    · exact hRB_open_cor hC _ _ (dOpenList_not_user ..) hdOp
    · rw [hRB_open_hon hC _ (dOpenList_not_user ..)]; exact hdOp
  refine ⟨he0, he1, hOp, fun hC => ?_, fun hNC => ?_⟩
  · obtain ⟨hrSub, hrDel, z, hzOut, hcSome, hec⟩ := hCor hC
    have hSt : 3 ≤ (sim₁.simSender s ot).stage ∧ sim₁.simSender s ot ≠ .aborted := by
      simp [hph, SimSenderPhase.stage]
    refine ⟨hrSub, hrDel, z, hzOut, by rw [hRB_bits _ hcSome]; exact hcSome, ?_⟩
    have hBA := simBlockABranch_of_bits_ext hS hC hAB hRB_bits d 0 (by unfold majWidth; omega)
      (Or.inl hSt)
    simpa only [hRB_bits _ hcSome, hBA] using hec
  · obtain ⟨hrSub, hFin⟩ := hHon hNC
    refine ⟨hrSub, fun hOp' => ?_⟩
    rw [hRB_open_hon hNC _ (finalCheckList_not_user ..)] at hOp'
    obtain ⟨hrDel, z, hzOut, hzBits⟩ := hFin hOp'
    exact ⟨hrDel, z, hzOut, by rw [hIdRB _ (by simp [hzBits])]; exact hzBits⟩

private theorem SenderSlotInv.of_bank_monotone_aux {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2}
    {ot : ℕ} {sim₁ sim₂ : ComOTSimState} {ideal₁ : ComOTState} {track₁ : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim₁ ideal₁ track₁)
    (hAB : sim₂.simABits s ot = sim₁.simABits s ot)
    (hRB_bits : ∀ id, ((sim₁.simHCom.hcom.bank (1 - s)).bits id).isSome = true →
      (sim₂.simHCom.hcom.bank (1 - s)).bits id = (sim₁.simHCom.hcom.bank (1 - s)).bits id)
    (hRB_open_cor : (1 - s) ∈ C → ∀ ids v, ids.all (· < c) = false →
      (sim₁.simHCom.hcom.bank (1 - s)).opened ids = some v →
      (sim₂.simHCom.hcom.bank (1 - s)).opened ids = some v)
    (hRA_ver : (1 - s) ∈ C → ∀ idD idA idB,
      sim₁.simHCom.andSlots (1 - s) idD = .verified idA idB →
      sim₂.simHCom.andSlots (1 - s) idD = .verified idA idB)
    (hUSome : (1 - s) ∈ C → (1 < (track₁ s ot).sOpenedAlign ∨ (track₁ s ot).sOpenedE = true) →
      ((sim₁.simHCom.hcom.bank (1 - s)).bits (uSlot c κ ot)).isSome = true) (hC : (1 - s) ∈ C) :
    ((track₁ s ot).rFailedAny = true → ∃ pIdx < (track₁ s ot).sOpenedCoin,
      sim₂.simABits s ot (rotIdx κ (decodePair κ pIdx).1 (decodePair κ pIdx).2
        ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx))
        (((sim₂.simHCom.hcom.bank (1 - s)).bits (bSlot c κ ot (decodePair κ pIdx).1
          (decodePair κ pIdx).2 ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx))).getD false) ≠
        some (((sim₂.simHCom.hcom.bank (1 - s)).bits (ySlot c κ ot (decodePair κ pIdx).1
          (decodePair κ pIdx).2 ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx))).getD false)) ∧
    (∀ pIdx < numPairs κ,
      (match sim₁.simSender s ot with
        | .auditVerify _ idx => pIdx < idx
        | ph => 7 ≤ ph.stage ∧ ph ≠ .aborted) →
      sim₂.simABits s ot (rotIdx κ (decodePair κ pIdx).1 (decodePair κ pIdx).2
        ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx))
        (((sim₂.simHCom.hcom.bank (1 - s)).bits (bSlot c κ ot (decodePair κ pIdx).1
          (decodePair κ pIdx).2 ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx))).getD false) =
        some (((sim₂.simHCom.hcom.bank (1 - s)).bits (ySlot c κ ot (decodePair κ pIdx).1
          (decodePair κ pIdx).2 ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx))).getD false)) ∧
    (∀ d, (sim₁.simSender s ot).data? = some d → ∀ j, 1 ≤ j → j < (track₁ s ot).sOpenedAlign →
      let u := ((sim₂.simHCom.hcom.bank (1 - s)).bits (uSlot c κ ot)).getD false
      (if u then d.align1 j else d.align0 j) =
        (simBlockABranch c κ s ot j d sim₂ ^^ simBlockABranch c κ s ot 0 d sim₂)) ∧
    (∀ d, (sim₁.simSender s ot).data? = some d → ∀ g (hg : g < (majCircuit κ).gates.length),
      g < senderVerCircLim κ (sim₁.simSender s ot) →
      let gate := (majCircuit κ).gates[g]'hg
      ((sim₂.simHCom.hcom.bank (1 - s)).bits (majWireSlot c κ ot gate.dst)).isSome = true ∧
      match gate with
      | .xor dst srcs const =>
        (sim₂.simHCom.hcom.bank (1 - s)).opened (circXorList c κ ot dst srcs) = some const
      | .and dst a b =>
        sim₂.simHCom.andSlots (1 - s) (majWireSlot c κ ot dst) =
          .verified (majWireSlot c κ ot a) (majWireSlot c κ ot b)) := by
  refine ⟨fun hFail => ?_, fun pIdx hpIdx hSt => ?_,
    fun d hd j hj1 hj2 => ?_, fun d hd g hg hgl => ?_⟩
  · obtain ⟨pIdx, hpIdx, hNe⟩ := hS.rFailedAnyWitness hC hFail
    refine ⟨pIdx, hpIdx, ?_⟩
    have hdec := decodePair_lt (lt_of_lt_of_le hpIdx (sOpenedCoin_le hS))
    have hbA := (hS.afterWaitRecvRot hC _ hdec.1 _ hdec.2
      ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx) (Or.inr (by omega))).1
    have hyA := (hS.afterWaitRecvRot hC _ hdec.1 _ hdec.2
      ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx) (Or.inr (by omega))).2
    dsimp only [decodePair] at hbA hyA hNe ⊢
    simpa only [hAB, hRB_bits _ hbA, hRB_bits _ hyA] using hNe
  · have hdec := decodePair_lt hpIdx
    have hCond : (match sim₁.simSender s ot with
        | .waitRecvRot _ idx => rotIdx κ (decodePair κ pIdx).1 (decodePair κ pIdx).2
            ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx) < idx
        | ph => 3 ≤ ph.stage ∧ ph ≠ .aborted) ∨ 0 < (track₁ s ot).sOpenedCoin := by
      left
      revert hSt
      cases sim₁.simSender s ot <;> simp [SimSenderPhase.stage]
    have hbA := (hS.afterWaitRecvRot hC _ hdec.1 _ hdec.2
      ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx) hCond).1
    have hyA := (hS.afterWaitRecvRot hC _ hdec.1 _ hdec.2
      ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx) hCond).2
    dsimp only [decodePair] at hbA hyA ⊢
    simpa only [hAB, hRB_bits _ hbA, hRB_bits _ hyA] using hS.corruptRecvAudPassed hC pIdx hpIdx hSt
  · have huSome := hUSome hC (Or.inl (by omega))
    have hjLt : j < majWidth κ := lt_of_lt_of_le hj2 (sOpenedAlign_le hS)
    have hSt : 3 ≤ (sim₁.simSender s ot).stage ∧ sim₁.simSender s ot ≠ .aborted := by
      have hAl := hS.sOpenedAlignEq
      revert hAl hd
      cases sim₁.simSender s ot <;>
        simp [SimSenderPhase.data?, SimSenderPhase.stage] <;> omega
    have hBAj := simBlockABranch_of_bits_ext hS hC hAB hRB_bits d j hjLt (Or.inl hSt)
    have hBA0 := simBlockABranch_of_bits_ext hS hC hAB hRB_bits d 0 (by unfold majWidth; omega)
      (Or.inl hSt)
    simpa only [hRB_bits _ huSome, hBAj, hBA0] using hS.corruptRecvAlignMatch hC d hd j hj1 hj2
  · obtain ⟨hBit, hGate⟩ := hS.corruptRecvVerCirc hC d hd g hg hgl
    refine ⟨by rw [hRB_bits _ hBit]; exact hBit, ?_⟩
    cases hgt : (majCircuit κ).gates[g]'hg with
    | xor dst srcs const =>
      simp only [hgt] at hGate ⊢
      refine hRB_open_cor hC _ _ ?_ hGate
      simp only [circXorList, List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inl (by have := majWireSlot_ge_cap c κ ot dst; omega)
    | and dst a b =>
      simp only [hgt] at hGate ⊢
      exact hRA_ver hC _ _ _ hGate

private theorem SenderSlotInv.of_bank_monotone {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2}
    {ot : ℕ} {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState} {track₁ track₂ : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim₁ ideal₁ track₁)
    (hPh : sim₂.simSender s ot = sim₁.simSender s ot)
    (hAnn : sim₂.simSenderAnn s ot = sim₁.simSenderAnn s ot)
    (hCR : sim₂.simSentCoinR s ot = sim₁.simSentCoinR s ot)
    (hAB : sim₂.simABits s ot = sim₁.simABits s ot)
    (hFOT : ∀ j k side, sim₂.simFOT s ⟨ot, j, k, side⟩ = sim₁.simFOT s ⟨ot, j, k, side⟩)
    (hIdOT : ideal₂.otSlots s ot = ideal₁.otSlots s ot)
    (hTr : track₂ s ot = track₁ s ot)
    (hIdSB : ∀ id, ((ideal₁.hcomAnd.hcom.bank s).bits id).isSome = true →
      (ideal₂.hcomAnd.hcom.bank s).bits id = (ideal₁.hcomAnd.hcom.bank s).bits id)
    (hIdRB : ∀ id, ((ideal₁.hcomAnd.hcom.bank (1 - s)).bits id).isSome = true →
      (ideal₂.hcomAnd.hcom.bank (1 - s)).bits id = (ideal₁.hcomAnd.hcom.bank (1 - s)).bits id)
    (hRB_bits : ∀ id, ((sim₁.simHCom.hcom.bank (1 - s)).bits id).isSome = true →
      (sim₂.simHCom.hcom.bank (1 - s)).bits id = (sim₁.simHCom.hcom.bank (1 - s)).bits id)
    (hRB_open_cor : (1 - s) ∈ C → ∀ ids v, ids.all (· < c) = false →
      (sim₁.simHCom.hcom.bank (1 - s)).opened ids = some v →
      (sim₂.simHCom.hcom.bank (1 - s)).opened ids = some v)
    (hRB_open_hon : (1 - s) ∉ C → ∀ ids, ids.all (· < c) = false →
      (sim₂.simHCom.hcom.bank (1 - s)).opened ids = (sim₁.simHCom.hcom.bank (1 - s)).opened ids)
    (hSB_open : ∀ ids, ids.all (· < c) = false →
      (sim₂.simHCom.hcom.bank s).opened ids = (sim₁.simHCom.hcom.bank s).opened ids)
    (hRA_ver : (1 - s) ∈ C → ∀ idD idA idB,
      sim₁.simHCom.andSlots (1 - s) idD = .verified idA idB →
      sim₂.simHCom.andSlots (1 - s) idD = .verified idA idB)
    (hUSome : (1 - s) ∈ C → (1 < (track₁ s ot).sOpenedAlign ∨ (track₁ s ot).sOpenedE = true) →
      ((sim₁.simHCom.hcom.bank (1 - s)).bits (uSlot c κ ot)).isSome = true) :
    SenderSlotInv C c oc κ s ot sim₂ ideal₂ track₂ := by
  have hSgl : ∀ x, c ≤ x → [x].all (· < c) = false := fun x hx => by
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_false_iff_not]; omega
  have hPair : ∀ x y, c ≤ x → [x, y].all (· < c) = false := fun x y hx => by
    simp only [List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact Or.inl (by omega)
  have hbPair : ∀ j k side, [bSlot c κ ot j k side, uSlot c κ ot].all (· < c) = false :=
    fun j k side => hPair _ _ (by unfold bSlot otBase; omega)
  refine
    { annMatch := fun sub h => by
        rw [hAnn] at h
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS.annMatch sub h
        exact ⟨hIdOT ▸ h1, h2, h3, h4, by simpa only [hIdSB _ h5] using h5,
          by simpa only [hIdSB _ h6] using h6⟩
      idealSubValid := fun sub h => by
        rw [hIdOT] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := hS.idealSubValid sub h
        exact ⟨h1, h2, h3, by simpa only [hIdSB _ h4] using h4, by simpa only [hIdSB _ h5] using h5⟩
      idleIff := by simpa only [hPh, hAnn] using hS.idleIff
      dataSub := fun d h => by
        rw [hPh] at h
        rw [hIdOT]
        exact hS.dataSub d h
      doneIff := fun sc sl => by simpa only [hPh, hIdOT] using hS.doneIff sc sl
      delHasSub := by simpa only [hIdOT] using hS.delHasSub
      abortedIff := by simpa only [hPh, hIdOT] using hS.abortedIff
      notBothDoneAborted := by simpa only [hIdOT] using hS.notBothDoneAborted
      idxBounds := by simpa only [hPh] using hS.idxBounds
      sOpenedCoinEq := by simpa only [hPh, hTr] using hS.sOpenedCoinEq
      sOpenedAlignEq := by simpa only [hPh, hTr] using hS.sOpenedAlignEq
      sOpenedEEq := by simpa only [hPh, hTr] using hS.sOpenedEEq
      sAlignZero := by simpa only [hTr] using hS.sAlignZero
      trackDataMatch := fun d hd => by
        rw [hPh] at hd ⊢
        rw [hTr]
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS.trackDataMatch d hd
        exact ⟨h1, h2, fun pIdx hpIdx => ⟨(h3 pIdx hpIdx).1, by
          have h3b := (h3 pIdx hpIdx).2
          dsimp only [decodePair] at h3b ⊢
          by_cases hC : (1 - s) ∈ C
          · exact hRB_open_cor hC _ _ (hbPair ..) h3b
          · rw [hRB_open_hon hC _ (hbPair ..)]
            exact h3b⟩,
          h4, h5, h6, h7, h8⟩
      waitFinalMatch := fun d sl e0 e1 hph => by
        rw [hPh] at hph
        rw [hTr]
        exact hS.of_bank_monotone_wf hAB hIdOT hIdRB hRB_bits hRB_open_cor hRB_open_hon
          d sl e0 e1 hph
      noEscapeRecv := fun hC => by simpa only [hTr] using hS.noEscapeRecv hC
      afterWaitRecvRot := fun hC j hj k hk side hSt => by
        rw [hPh, hTr] at hSt
        obtain ⟨hb, hy⟩ := hS.afterWaitRecvRot hC j hj k hk side hSt
        exact ⟨by simpa only [hRB_bits _ hb] using hb, by simpa only [hRB_bits _ hy] using hy⟩
      rFailedAnyWitness := fun hC hFail => by
        rw [hTr] at hFail ⊢
        exact (hS.of_bank_monotone_aux hAB hRB_bits hRB_open_cor hRA_ver hUSome hC).1 hFail
      corruptRecvDeltaOpened := fun hC hPast pIdx hpIdx => by
        rw [hTr] at hPast ⊢
        exact hRB_open_cor hC _ _ (hbPair ..)
          (hS.corruptRecvDeltaOpened hC hPast pIdx hpIdx)
      pivotValid := fun hC j hj k hk => by
        rw [hTr] at hk ⊢
        obtain ⟨hkLt, hpLt, hSafe⟩ := hS.pivotValid hC j hj k hk
        have hb := (hS.afterWaitRecvRot hC j hj k hkLt
          (trSurv κ (track₁ s ot) j k) (Or.inr (by omega))).1
        exact ⟨hkLt, hpLt, by simpa only [recvSideSafe, hRB_bits _ hb, hFOT] using hSafe⟩
      corruptRecvCoinOpenTrack := fun hC pIdx hpIdx => by
        rw [hTr] at hpIdx ⊢
        exact hS.of_bank_monotone_corrupt hAB hRB_bits hC pIdx hpIdx
      corruptRecvAudPassed := fun hC pIdx hpIdx hSt => by
        rw [hPh] at hSt
        rw [hTr]
        exact (hS.of_bank_monotone_aux hAB hRB_bits hRB_open_cor hRA_ver hUSome hC).2.1
          pIdx hpIdx hSt
      corruptRecvNoFailAfterAudit := fun hC hSt hne => by
        rw [hPh] at hSt hne
        rw [hTr]
        exact hS.corruptRecvNoFailAfterAudit hC hSt hne
      corruptRecvVerZ := fun hC d hd j hj => by
        rw [hPh] at hd hj
        obtain ⟨hz, hop⟩ := hS.corruptRecvVerZ hC d hd j hj
        refine ⟨by simpa only [hRB_bits _ hz] using hz, hRB_open_cor hC _ _ ?_ hop⟩
        simp only [zCheckList, List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not,
          zSlot, otBase]
        exact Or.inl (by omega)
      corruptRecvAlignMatch := fun hC d hd j hj1 hj2 => by
        rw [hPh] at hd
        rw [hTr] at hj2
        exact (hS.of_bank_monotone_aux hAB hRB_bits hRB_open_cor hRA_ver hUSome hC).2.2.1
          d hd j hj1 hj2
      corruptRecvVerCirc := fun hC d hd g hg hgl => by
        rw [hPh] at hd hgl
        exact (hS.of_bank_monotone_aux hAB hRB_bits hRB_open_cor hRA_ver hUSome hC).2.2.2
          d hd g hg hgl
      corruptRecvNoEarlySub := fun hC hSt => by
        rw [hPh] at hSt
        rw [hIdOT]
        exact hS.corruptRecvNoEarlySub hC hSt
      honestAudOpened := fun hNC pIdx hpIdx => by
        rw [hTr] at hpIdx ⊢
        rw [hAB]
        have hcs : c ≤ cSSlot c κ ot (decodePair κ pIdx).1 (decodePair κ pIdx).2 := by
          unfold cSSlot otBase
          omega
        have ha0 : c ≤ a0Slot c κ ot (decodePair κ pIdx).1 (decodePair κ pIdx).2
            ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx) := by
              unfold a0Slot otBase
              omega
        have ha1 : c ≤ a1Slot c κ ot (decodePair κ pIdx).1 (decodePair κ pIdx).2
            ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx) := by
              unfold a1Slot otBase
              omega
        dsimp only [decodePair] at hcs ha0 ha1 ⊢
        simpa only [hSB_open _ (hSgl _ hcs), hSB_open _ (hSgl _ ha0), hSB_open _ (hSgl _ ha1)] using
          hS.honestAudOpened hNC pIdx hpIdx
      honestCSOpenDom := fun pIdx hpIdx v hv => by
        rw [hTr]
        have hcs : c ≤ cSSlot c κ ot (decodePair κ pIdx).1 (decodePair κ pIdx).2 := by
          unfold cSSlot otBase
          omega
        dsimp only [decodePair] at hcs hv ⊢
        rw [hSB_open _ (hSgl _ hcs)] at hv
        exact hS.honestCSOpenDom pIdx hpIdx v hv
      honestCRSync := fun hNC pIdx hpIdx hSt => by
        rw [hPh, hTr] at hSt
        rw [hCR, hTr]
        exact hS.honestCRSync hNC pIdx hpIdx hSt
      noEarlyEOpen := fun surv0 delta0 br sl hsl hSt => by
        rw [hPh] at hSt
        rw [hSB_open _ (eOpenList_not_user ..)]
        exact hS.noEarlyEOpen surv0 delta0 br sl hsl hSt
      honestEOpened := fun d slotC e0 e1 hph => by
        rw [hPh] at hph
        rw [hTr]
        simpa only [hSB_open _ (eOpenList_not_user ..)] using hS.honestEOpened d slotC e0 e1 hph
      honestAlignOpenDom := fun hNC surv delta br j hj1 hj2 v hv => by
        rw [hTr]
        rw [hSB_open _ (alignList_not_user ..)] at hv
        exact hS.honestAlignOpenDom hNC surv delta br j hj1 hj2 v hv
      honestEOpenDom := fun hNC surv0 delta0 br sl hsl v hv => by
        rw [hTr, hIdOT]
        rw [hSB_open _ (eOpenList_not_user ..)] at hv
        exact hS.honestEOpenDom hNC surv0 delta0 br sl hsl v hv }

private theorem RecvSlotInv.of_bank_monotone_side {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2}
    {ot : ℕ} {sim₁ sim₂ : ComOTSimState} {ideal₁ : ComOTState} {track₁ : MidTrack}
    (hR : RecvSlotInv C c oc κ s ot sim₁ ideal₁ track₁)
    (hFOT_send : ∀ j k side,
      ((sim₁.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs.isSome = true →
      ((sim₂.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs =
        ((sim₁.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs)
    (hSB_bits : ∀ id, ((sim₁.simHCom.hcom.bank s).bits id).isSome = true →
      (sim₂.simHCom.hcom.bank s).bits id = (sim₁.simHCom.hcom.bank s).bits id)
    {j k : ℕ} (hj : j < majWidth κ) (hk : k < privRep κ) (side β : Bool)
    (hCond : (match sim₁.simRecv s ot with
      | .rotRecv _ idx => rotIdx κ j k side < idx
      | ph => 3 ≤ ph.stage ∧ ph ≠ .aborted) ∨ 0 < (track₁ s ot).rCoinSent) :
    sideDisagree sim₂ c κ s ot j k side β = sideDisagree sim₁ c κ s ot j k side β := by
  obtain ⟨ha0, ha1, hsm⟩ := hR.afterRotRecv j hj k hk side hCond
  have haS : ((sim₁.simHCom.hcom.bank s).bits (aSlot c κ ot j k side β)).isSome = true := by
    cases β <;> assumption
  unfold sideDisagree; dsimp only; rw [hSB_bits _ haS, hFOT_send j k side hsm]

private theorem RecvSlotInv.of_bank_monotone_corrupt {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2}
    {ot : ℕ} {sim₁ sim₂ : ComOTSimState} {ideal₁ : ComOTState} {track₁ : MidTrack}
    (hR : RecvSlotInv C c oc κ s ot sim₁ ideal₁ track₁)
    (hFOT_send : ∀ j k side,
      ((sim₁.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs.isSome = true →
      ((sim₂.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs =
        ((sim₁.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs)
    (hSB_bits : ∀ id, ((sim₁.simHCom.hcom.bank s).bits id).isSome = true →
      (sim₂.simHCom.hcom.bank s).bits id = (sim₁.simHCom.hcom.bank s).bits id) (hC : s ∈ C) :
    (∀ pIdx < (track₁ s ot).rCoinSent,
      ((track₁ s ot).sFailedAny = false →
        sideDisagree sim₂ c κ s ot (decodePair κ pIdx).1 (decodePair κ pIdx).2
          ((track₁ s ot).rAudSide pIdx) ((track₁ s ot).rAudB pIdx) = false) ∧
      ((track₁ s ot).sBadBlock (decodePair κ pIdx).1 = false →
        sideConsistent sim₂ c κ s ot (decodePair κ pIdx).1 (decodePair κ pIdx).2
          (!((track₁ s ot).rAudSide pIdx)) = true)) ∧
    ((track₁ s ot).sFailedAny = true → ∃ pIdx < (track₁ s ot).rCoinSent,
      sideDisagree sim₂ c κ s ot (decodePair κ pIdx).1 (decodePair κ pIdx).2
        ((track₁ s ot).rAudSide pIdx) ((track₁ s ot).rAudB pIdx) = true) ∧
    (∀ pIdx < numPairs κ,
      (match sim₁.simRecv s ot with
        | .auditStep _ idx => pIdx < idx
        | ph => 6 ≤ ph.stage ∧ ph ≠ .aborted) →
      sideDisagree sim₂ c κ s ot (decodePair κ pIdx).1 (decodePair κ pIdx).2
        ((track₁ s ot).rAudSide pIdx) ((track₁ s ot).rAudB pIdx) = false) := by
  refine ⟨fun pIdx hpIdx => ?_, fun hFail => ?_, fun pIdx hpIdx hSt => ?_⟩
  · have hdec := decodePair_lt (lt_of_lt_of_le hpIdx (rCoinSent_le hR))
    have hSide := fun side β =>
      hR.of_bank_monotone_side hFOT_send hSB_bits hdec.1 hdec.2 side β (Or.inr (by omega))
    have hCons : ∀ side,
        sideConsistent sim₂ c κ s ot (decodePair κ pIdx).1 (decodePair κ pIdx).2 side =
          sideConsistent sim₁ c κ s ot (decodePair κ pIdx).1 (decodePair κ pIdx).2 side :=
      fun side => by unfold sideConsistent; rw [hSide side false, hSide side true]
    dsimp only [decodePair] at hSide hCons ⊢
    simpa only [hSide, hCons] using hR.corruptSendCoinTrack hC pIdx hpIdx
  · obtain ⟨pIdx, hpIdx, hDis⟩ := hR.sFailedAnyWitness hC hFail
    have hdec := decodePair_lt (lt_of_lt_of_le hpIdx (rCoinSent_le hR))
    have hSide := hR.of_bank_monotone_side hFOT_send hSB_bits hdec.1 hdec.2
      ((track₁ s ot).rAudSide pIdx) ((track₁ s ot).rAudB pIdx) (Or.inr (by omega))
    dsimp only [decodePair] at hSide hDis ⊢
    exact ⟨pIdx, hpIdx, by rw [hSide]; exact hDis⟩
  · have hdec := decodePair_lt hpIdx
    have hCond : (match sim₁.simRecv s ot with
        | .rotRecv _ idx => rotIdx κ (decodePair κ pIdx).1 (decodePair κ pIdx).2
            ((track₁ s ot).rAudSide pIdx) < idx
        | ph => 3 ≤ ph.stage ∧ ph ≠ .aborted) ∨ 0 < (track₁ s ot).rCoinSent := by
      left; revert hSt; cases sim₁.simRecv s ot <;> simp [SimRecvPhase.stage]
    have hSide := hR.of_bank_monotone_side hFOT_send hSB_bits hdec.1 hdec.2
      ((track₁ s ot).rAudSide pIdx) ((track₁ s ot).rAudB pIdx) hCond
    dsimp only [decodePair] at hSide ⊢
    rw [hSide]; exact hR.corruptSendAudPassed hC pIdx hpIdx hSt

private theorem RecvSlotInv.of_bank_monotone {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2}
    {ot : ℕ} {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState} {track₁ track₂ : MidTrack}
    (hR : RecvSlotInv C c oc κ s ot sim₁ ideal₁ track₁)
    (hRPh : sim₂.simRecv s ot = sim₁.simRecv s ot)
    (hRAnn : sim₂.simRecvAnn s ot = sim₁.simRecvAnn s ot)
    (hSPh : sim₂.simSender s ot = sim₁.simSender s ot)
    (hCR : sim₂.simSentCoinR s ot = sim₁.simSentCoinR s ot)
    (hFOT_send : ∀ j k side,
      ((sim₁.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs.isSome = true →
      ((sim₂.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs =
        ((sim₁.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs)
    (hIdOT : ideal₂.otSlots s ot = ideal₁.otSlots s ot)
    (hTr : track₂ s ot = track₁ s ot)
    (hIdRB : ∀ id, ((ideal₁.hcomAnd.hcom.bank (1 - s)).bits id).isSome = true →
      (ideal₂.hcomAnd.hcom.bank (1 - s)).bits id = (ideal₁.hcomAnd.hcom.bank (1 - s)).bits id)
    (hSB_bits : ∀ id, ((sim₁.simHCom.hcom.bank s).bits id).isSome = true →
      (sim₂.simHCom.hcom.bank s).bits id = (sim₁.simHCom.hcom.bank s).bits id)
    (hSB_open_mono : ∀ ids v, ids.all (· < c) = false →
      (sim₁.simHCom.hcom.bank s).opened ids = some v →
      (sim₂.simHCom.hcom.bank s).opened ids = some v)
    (hRB_open : ∀ ids, ids.all (· < c) = false →
      (sim₂.simHCom.hcom.bank (1 - s)).opened ids = (sim₁.simHCom.hcom.bank (1 - s)).opened ids)
    (hRB_scratch : ∀ off < comOTStride κ,
      ((sim₂.simHCom.hcom.bank (1 - s)).bits (otBase c κ ot + off)).isSome = true →
      ((sim₁.simHCom.hcom.bank (1 - s)).bits (otBase c κ ot + off)).isSome = true) :
    RecvSlotInv C c oc κ s ot sim₂ ideal₂ track₂ := by
  refine
    { annMatch := fun sub h => by
        rw [hRAnn] at h
        obtain ⟨h1, h2, h3, h4⟩ := hR.annMatch sub h
        exact ⟨by rw [hIdOT]; exact h1, h2, h3, by rw [hIdRB _ h4]; exact h4⟩
      idealSubValid := fun sub h => by
        rw [hIdOT] at h
        obtain ⟨h1, h2, h3⟩ := hR.idealSubValid sub h
        exact ⟨h1, h2, by rw [hIdRB _ h3]; exact h3⟩
      idleIff := by simpa only [hRPh, hRAnn] using hR.idleIff
      dataSub := fun d h => by
        rw [hRPh] at h
        rw [hIdOT]
        exact hR.dataSub d h
      doneIff := fun s0 s1 sl => by simpa only [hRPh, hIdOT] using hR.doneIff s0 s1 sl
      doneHasOut := fun s0 s1 sl h => by
        rw [hRPh] at h
        rw [hIdOT]
        exact hR.doneHasOut s0 s1 sl h
      delHasSub := by simpa only [hIdOT] using hR.delHasSub
      abortedIff := by simpa only [hRPh, hIdOT] using hR.abortedIff
      notBothDoneAborted := by simpa only [hIdOT] using hR.notBothDoneAborted
      idxBounds := by simpa only [hRPh] using hR.idxBounds
      rCoinSentEq := by simpa only [hRPh, hTr] using hR.rCoinSentEq
      rAuditedEq := fun hNC => by simpa only [hRPh, hTr] using hR.rAuditedEq hNC
      rOpenedDeltaEq := by simpa only [hRPh, hTr] using hR.rOpenedDeltaEq
      rOpenedDEq := by simpa only [hRPh, hTr] using hR.rOpenedDEq
      rAlignZero := by simpa only [hTr] using hR.rAlignZero
      sentCoinRDom := fun pIdx => by simpa only [hCR, hTr] using hR.sentCoinRDom pIdx
      trackDataMatch := fun d hd => by
        rw [hRPh] at hd ⊢
        rw [hTr, hCR]
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hR.trackDataMatch d hd
        refine ⟨h1, fun hC pIdx hpIdx => ?_, h3, h4, h5, h6, fun j hj1 hj2 => ?_, h8⟩
        · have hdec := decodePair_lt (lt_of_lt_of_le hpIdx (rCoinSent_le hR))
          have hcs := hR.afterWaitCoinS hC _ hdec.1 _ hdec.2 (Or.inr (by omega))
          dsimp only [decodePair] at hcs ⊢
          simpa only [hSB_bits _ hcs] using h2 hC pIdx hpIdx
        · obtain ⟨ha0, ha1⟩ := h7 j hj1 hj2
          exact ⟨hSB_open_mono _ _ (alignList_not_user ..) ha0,
            hSB_open_mono _ _ (alignList_not_user ..) ha1⟩
      noEscapeSend := fun hC => by simpa only [hTr] using hR.noEscapeSend hC
      afterRotRecv := fun j hj k hk side hSt => by
        rw [hRPh, hTr] at hSt
        obtain ⟨ha0, ha1, hsm⟩ := hR.afterRotRecv j hj k hk side hSt
        exact ⟨by rw [hSB_bits _ ha0]; exact ha0, by rw [hSB_bits _ ha1]; exact ha1,
          by
            rw [hFOT_send j k side hsm]
            exact hsm⟩
      recvScratchHasSender :=
        ⟨fun j hj k hk side hy => by
          have hoff : 5 * numPairs κ + 2 * rotIdx κ j k side + 1 < comOTStride κ := by
            have := rotIdx_lt hj hk side
            unfold numRots at this
            unfold comOTStride
            omega
          have hy1 : ((sim₁.simHCom.hcom.bank (1 - s)).bits (ySlot c κ ot j k side)).isSome =
              true := by simpa only [ySlot, Nat.add_assoc] using hRB_scratch _ hoff (by
                simpa only [ySlot, Nat.add_assoc] using hy)
          have hsm := hR.recvScratchHasSender.1 j hj k hk side hy1
          rw [hFOT_send j k side hsm]
          exact hsm,
         fun ⟨off, h1, h2, h3⟩ j hj k hk side => by
          have hsm := hR.recvScratchHasSender.2 ⟨off, h1, h2, hRB_scratch off h2 h3⟩ j hj k hk side
          rw [hFOT_send j k side hsm]
          exact hsm⟩
      afterWaitCoinS := fun hC j hj k hk hSt => by
        rw [hRPh, hTr] at hSt
        have hcs := hR.afterWaitCoinS hC j hj k hk hSt
        rw [hSB_bits _ hcs]
        exact hcs
      corruptSendCoinTrack := fun hC pIdx hpIdx => by
        rw [hTr] at hpIdx ⊢
        exact (hR.of_bank_monotone_corrupt hFOT_send hSB_bits hC).1 pIdx hpIdx
      sFailedAnyWitness := fun hC hFail => by
        rw [hTr] at hFail ⊢
        exact (hR.of_bank_monotone_corrupt hFOT_send hSB_bits hC).2.1 hFail
      corruptSendAudPassed := fun hC pIdx hpIdx hSt => by
        rw [hRPh] at hSt
        rw [hTr]
        exact (hR.of_bank_monotone_corrupt hFOT_send hSB_bits hC).2.2 pIdx hpIdx hSt
      corruptSendNoFailAfterAudit := fun hC hSt hne => by
        rw [hRPh] at hSt hne
        rw [hTr]
        exact hR.corruptSendNoFailAfterAudit hC hSt hne
      corruptSenderNoEarlySub := fun hC hSt => by
        rw [hRPh] at hSt
        rw [hIdOT]
        exact hR.corruptSenderNoEarlySub hC hSt
      honestPairSync := fun hNC d hd pIdx hpIdx => by
        rw [hRPh] at hd hpIdx
        rw [hSPh, hTr]
        exact hR.honestPairSync hNC d hd pIdx hpIdx
      rDeltaOpened := fun pIdx hpIdx => by
        rw [hTr] at hpIdx ⊢
        have hnu : [bSlot c κ ot (decodePair κ pIdx).1 (decodePair κ pIdx).2
            !(track₁ s ot).rAudSide pIdx, uSlot c κ ot].all (· < c) = false := by
          simp only [List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, bSlot, otBase]
          exact Or.inl (by omega)
        dsimp only [decodePair] at hnu ⊢
        rw [hRB_open _ hnu]
        exact hR.rDeltaOpened pIdx hpIdx
      rDBitOpened := fun hD d hd => by
        rw [hTr] at hD ⊢
        rw [hRPh] at hd
        rw [hRB_open _ (dOpenList_not_user ..)]
        exact hR.rDBitOpened hD d hd
      noEarlyFinalOpen := fun sOut sC e0 e1 hlt hSt => by
        rw [hRPh, hTr] at hSt
        rw [hRB_open _ (finalCheckList_not_user ..)]
        exact hR.noEarlyFinalOpen sOut sC e0 e1 hlt hSt
      rDeltaOpenDom := fun j hj k hk side v hv => by
        have hnu : ([bSlot c κ ot j k side, uSlot c κ ot]).all (· < c) = false := by
          simp only [List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, bSlot, otBase]
          exact Or.inl (by omega)
        rw [hRB_open _ hnu] at hv
        rw [hTr]
        exact hR.rDeltaOpenDom j hj k hk side v hv
      rDOpenDom := fun sc hsc v hv => by
        rw [hRB_open _ (dOpenList_not_user ..)] at hv
        rw [hTr]
        exact hR.rDOpenDom sc hsc v hv }

/-! ### Synchronization preservation (`simSyncCommit`, `simSyncOpen`, `simSyncAnd`, `simSyncOT`) -/

private theorem bankRel_commitSlot_user {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hb : BankRel C c oc κ p sim ideal)
    (hp : p ∉ C) {id : ℕ} (hid : id < c)
    (hIdeal : ((ideal.hcomAnd.hcom.bank p).bits id).isSome = true) :
    BankRel C c oc κ p (sim.commitSlot p id false) ideal := by
  have hEq : (sim.commitSlot p id false).simHCom.hcom.bank p =
      { sim.simHCom.hcom.bank p with
        bits := Function.update (sim.simHCom.hcom.bank p).bits id (some false) } := by
    simp [ComOTSimState.commitSlot, ComOTSimState.setBank]
  refine
    { simCap := by rw [hEq]; exact hb.simCap
      idealCap := hb.idealCap, abortedEq := by simpa only [hEq] using hb.abortedEq
      comDelUser := fun j hj => by simpa only [hEq] using hb.comDelUser j hj
      openDelUser := fun l hl => by simpa only [hEq] using hb.openDelUser l hl
      simBitsLt := fun j hj => by
        rw [hEq] at hj
        dsimp only at hj
        by_cases hji : j = id
        · subst hji
          omega
        · rw [Function.update_of_ne hji] at hj
          exact hb.simBitsLt j hj
      idealBitsLt := hb.idealBitsLt
      comDelBits := fun j hj => by
        rw [hEq] at hj ⊢
        dsimp only at hj ⊢
        by_cases hji : j = id
        · subst hji
          simp
        · rw [Function.update_of_ne hji]
          exact hb.comDelBits j hj
      openDelOpened := fun l hl => by
        rw [hEq] at hl ⊢
        exact hb.openDelOpened l hl
      idealComDelBits := hb.idealComDelBits, idealOpenDelOpened := hb.idealOpenDelOpened
      idealOpenedXor := hb.idealOpenedXor
      corruptBits := fun hC => absurd hC hp, corruptOpened := fun hC => absurd hC hp
      corruptOpenedXor := fun hC => absurd hC hp, corruptAndHolds := fun hC => absurd hC hp
      corruptAndUser := fun hC => absurd hC hp
      honestBitsSub := fun _ j hj hSome => by
        rw [hEq] at hSome
        dsimp only at hSome
        by_cases hji : j = id
        · subst hji
          exact hIdeal
        · rw [Function.update_of_ne hji] at hSome
          exact hb.honestBitsSub hp j hj hSome
      honestOpenedSub := fun _ => by simpa only [hEq] using hb.honestOpenedSub hp
      honestAndUser := hb.honestAndUser
      honestScratchBits := fun _ j hge hlt exp hexp => by
        rw [hEq]
        dsimp only
        rw [Function.update_of_ne (by omega)]
        exact hb.honestScratchBits hp j hge hlt exp hexp }

private theorem goodInv_commitSlot_user {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {p : Fin 2} (hp : p ∉ C)
    {id : ℕ} (hid : id < cap κ) (hNone : (sim.simHCom.hcom.bank p).bits id = none)
    (hIdeal : ((ideal.hcomAnd.hcom.bank p).bits id).isSome = true) :
    GoodInv C cap otCap κ (sim.commitSlot p id false) ideal track := by
  let sim' := sim.commitSlot p id false
  have hne : ∀ q ≠ p, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q := fun q hq => by
    simp [sim', ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hq]
  have heq : sim'.simHCom.hcom.bank p = { sim.simHCom.hcom.bank p with
      bits := Function.update (sim.simHCom.hcom.bank p).bits id (some false) } := by
    simp [sim', ComOTSimState.commitSlot, ComOTSimState.setBank]
  have hbits_ext : ∀ q j, ((sim.simHCom.hcom.bank q).bits j).isSome = true →
      (sim'.simHCom.hcom.bank q).bits j = (sim.simHCom.hcom.bank q).bits j := fun q j hj => by
    by_cases hqp : q = p
    · subst hqp
      rw [heq]
      dsimp only
      exact Function.update_of_ne (fun h => by subst h; simp [hNone] at hj) _ _
    · rw [hne q hqp]
  have hopen_eq : ∀ q, (sim'.simHCom.hcom.bank q).opened = (sim.simHCom.hcom.bank q).opened := by
    intro q
    by_cases hqp : q = p
    · subst hqp
      rw [heq]
    · rw [hne q hqp]
  refine
    { otCapEq := hInv.otCapEq
      bankRel := fun q => by
        by_cases hqp : q = p
        · subst hqp
          exact bankRel_commitSlot_user (hInv.bankRel q) hp hid hIdeal
        · exact (hInv.bankRel q).congr (hne q hqp) rfl rfl rfl rfl rfl
      fotRel :=
        { hInv.fotRel with
          simABitsKnown := fun dir hdir otId hot j hj k hk side β hSome => by
            rcases hInv.fotRel.simABitsKnown dir hdir otId hot j hj k hk side β hSome with
              h1 | ⟨h2, h3⟩
            · exact Or.inl h1
            · refine Or.inr ⟨h2, h3.imp (fun h => h) fun ⟨hC, hSide, hβ⟩ => ⟨hC, hSide, ?_⟩⟩
              rw [hne _ (fun h => hp (h ▸ hC))]
              exact hβ }
      senderSlot := fun s hs otId hot =>
        (hInv.senderSlot s hs otId hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ => rfl) rfl rfl
          (fun _ _ => rfl) (fun _ _ => rfl) (hbits_ext (1 - s))
          (fun _ _ _ _ ho => by rw [hopen_eq]; exact ho) (fun _ _ _ => congrFun (hopen_eq _) _)
          (fun _ _ => congrFun (hopen_eq _) _) (fun _ _ _ _ h => h)
          (fun hC hPast => corruptRecv_uSlot_isSome hInv hs hC hot hPast)
      recvSlot := fun s hr otId hot =>
        (hInv.recvSlot s hr otId hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl rfl
          (fun _ _ => rfl) (hbits_ext s) (fun _ _ _ ho => by rw [hopen_eq]; exact ho)
          (fun _ _ => congrFun (hopen_eq _) _) (fun off _ hSome => by
            by_cases hrp : 1 - s = p
            · rw [hrp, heq] at hSome
              dsimp only at hSome
              rw [Function.update_of_ne (by unfold otBase; omega)] at hSome
              simpa only [hrp] using hSome
            · rw [hne (1 - s) hrp] at hSome
              exact hSome)
      corruptSenderIdle := hInv.corruptSenderIdle, corruptRecvIdle := hInv.corruptRecvIdle
      outOfRangeIdle := hInv.outOfRangeIdle }

private theorem bankRel_openSlot_user {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hb : BankRel C c oc κ p sim ideal)
    (hp : p ∉ C) {ids : List ℕ} {v : Bool}
    (hIdeal : (ideal.hcomAnd.hcom.bank p).opened ids = some v) :
    BankRel C c oc κ p (sim.openSlot p ids v) ideal := by
  have hEq : (sim.openSlot p ids v).simHCom.hcom.bank p =
      { sim.simHCom.hcom.bank p with
        opened := Function.update (sim.simHCom.hcom.bank p).opened ids (some v) } := by
    simp [ComOTSimState.openSlot, ComOTSimState.setBank]
  refine
    { simCap := by rw [hEq]; exact hb.simCap
      idealCap := hb.idealCap, abortedEq := by simpa only [hEq] using hb.abortedEq
      comDelUser := fun j hj => by simpa only [hEq] using hb.comDelUser j hj
      openDelUser := fun l hl => by simpa only [hEq] using hb.openDelUser l hl
      simBitsLt := fun j hj => by
        rw [hEq] at hj
        exact hb.simBitsLt j hj
      idealBitsLt := hb.idealBitsLt
      comDelBits := fun j hj => by
        rw [hEq] at hj ⊢
        exact hb.comDelBits j hj
      openDelOpened := fun l hl => by
        rw [hEq] at hl ⊢
        dsimp only at hl ⊢
        by_cases hli : l = ids
        · subst hli
          simp
        · rw [Function.update_of_ne hli]
          exact hb.openDelOpened l hl
      idealComDelBits := hb.idealComDelBits, idealOpenDelOpened := hb.idealOpenDelOpened
      idealOpenedXor := hb.idealOpenedXor
      corruptBits := fun hC => absurd hC hp, corruptOpened := fun hC => absurd hC hp
      corruptOpenedXor := fun hC => absurd hC hp, corruptAndHolds := fun hC => absurd hC hp
      corruptAndUser := fun hC => absurd hC hp
      honestBitsSub := fun _ => by simpa only [hEq] using hb.honestBitsSub hp
      honestOpenedSub := fun _ l w hl hw => by
        rw [hEq] at hw
        dsimp only at hw
        by_cases hli : l = ids
        · subst hli
          simp only [Function.update_self, Option.some.injEq] at hw
          rw [← hw]
          exact hIdeal
        · rw [Function.update_of_ne hli] at hw
          exact hb.honestOpenedSub hp l w hl hw
      honestAndUser := hb.honestAndUser
      honestScratchBits := fun _ => by
        rw [hEq]
        exact hb.honestScratchBits hp }

private theorem goodInv_openSlot_user {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {p : Fin 2} (hp : p ∉ C)
    {ids : List ℕ} {v : Bool} (hids : ids.all (· < cap κ) = true)
    (hIdeal : (ideal.hcomAnd.hcom.bank p).opened ids = some v) :
    GoodInv C cap otCap κ (sim.openSlot p ids v) ideal track := by
  let sim' := sim.openSlot p ids v
  have hne : ∀ q ≠ p, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q := fun q hq => by
    simp [sim', ComOTSimState.openSlot, ComOTSimState.setBank, Function.update_of_ne hq]
  have heq : sim'.simHCom.hcom.bank p = { sim.simHCom.hcom.bank p with
      opened := Function.update (sim.simHCom.hcom.bank p).opened ids (some v) } := by
    simp [sim', ComOTSimState.openSlot, ComOTSimState.setBank]
  have hbits_eq : ∀ q, ((sim.openSlot p ids v).simHCom.hcom.bank q).bits =
      (sim.simHCom.hcom.bank q).bits := by
    intro q
    by_cases hqp : q = p
    · subst hqp
      rw [heq]
    · rw [hne q hqp]
  have hopen_nu : ∀ q l, l.all (· < cap κ) = false →
      (sim'.simHCom.hcom.bank q).opened l = (sim.simHCom.hcom.bank q).opened l := fun q l hnu => by
    by_cases hqp : q = p
    · subst hqp
      rw [heq]
      exact Function.update_of_ne (fun h => by rw [h, hids] at hnu; cases hnu) _ _
    · rw [hne q hqp]
  refine
    { otCapEq := hInv.otCapEq
      bankRel := fun q => by
        by_cases hqp : q = p
        · subst hqp
          exact bankRel_openSlot_user (hInv.bankRel q) hp hIdeal
        · exact (hInv.bankRel q).congr (hne q hqp) rfl rfl rfl rfl rfl
      fotRel :=
        { hInv.fotRel with
          simABitsKnown := fun dir hdir otId hot j hj k hk side β hSome => by
            have hF : (sim.openSlot p ids v).simFOT = sim.simFOT := rfl
            have hA : (sim.openSlot p ids v).simABits = sim.simABits := rfl
            simpa only [hF, hA, hbits_eq] using
              hInv.fotRel.simABitsKnown dir hdir otId hot j hj k hk side β hSome }
      senderSlot := fun s hs otId hot =>
        (hInv.senderSlot s hs otId hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ => rfl) rfl rfl
          (fun _ _ => rfl) (fun _ _ => rfl) (fun id _ => congrFun (hbits_eq _) id)
          (fun _ l _ hnu ho => by rw [hopen_nu _ l hnu]; exact ho) (fun _ => hopen_nu _)
          (hopen_nu s) (fun _ _ _ _ h => h)
          (fun hC hPast => corruptRecv_uSlot_isSome hInv hs hC hot hPast)
      recvSlot := fun s hr otId hot =>
        (hInv.recvSlot s hr otId hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl rfl
          (fun _ _ => rfl) (fun id _ => congrFun (hbits_eq _) id)
          (fun l _ hnu ho => by rw [hopen_nu _ l hnu]; exact ho) (hopen_nu (1 - s))
          (fun _ _ hy => by rw [hbits_eq] at hy; exact hy)
      corruptSenderIdle := hInv.corruptSenderIdle, corruptRecvIdle := hInv.corruptRecvIdle
      outOfRangeIdle := hInv.outOfRangeIdle }

private theorem goodInv_setAnd_user {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {p : Fin 2} (hp : p ∉ C)
    {idD idA idB : ℕ} (hIdeal : ideal.hcomAnd.andSlots p idD = .pending idA idB) :
    GoodInv C cap otCap κ
      { sim with simHCom := sim.simHCom.setAnd p idD (.pending idA idB) } ideal track := by
  let sim' : ComOTSimState := { sim with simHCom := sim.simHCom.setAnd p idD (.pending idA idB) }
  refine
    { otCapEq := hInv.otCapEq
      bankRel := fun q => by
        by_cases hqp : q = p
        · subst hqp; have hb := hInv.bankRel q
          refine
            { simCap := hb.simCap, idealCap := hb.idealCap, abortedEq := hb.abortedEq
              comDelUser := hb.comDelUser, openDelUser := hb.openDelUser
              simBitsLt := hb.simBitsLt, idealBitsLt := hb.idealBitsLt
              comDelBits := hb.comDelBits, openDelOpened := hb.openDelOpened
              idealComDelBits := hb.idealComDelBits, idealOpenDelOpened := hb.idealOpenDelOpened
              idealOpenedXor := hb.idealOpenedXor, corruptBits := hb.corruptBits
              corruptOpened := hb.corruptOpened, corruptOpenedXor := hb.corruptOpenedXor
              corruptAndHolds := fun hC => absurd hC hp, corruptAndUser := fun hC => absurd hC hp
              honestBitsSub := hb.honestBitsSub, honestOpenedSub := hb.honestOpenedSub
              honestAndUser := fun _ idD' hid' => by
                by_cases heq : idD' = idD
                · subst heq; simp [HComAndState.setAnd, hIdeal]
                · simp only [HComAndState.setAnd, Function.update_self, Function.update_of_ne heq]
                  exact hb.honestAndUser hp idD' hid'
              honestScratchBits := hb.honestScratchBits }
        · exact (hInv.bankRel q).congr rfl rfl (by simp [HComAndState.setAnd,
            Function.update_of_ne hqp]) rfl rfl rfl
      fotRel := hInv.fotRel.congr_hcom rfl rfl rfl rfl rfl
      senderSlot := fun s hs otId hot =>
        (hInv.senderSlot s hs otId hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ => rfl) rfl rfl
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ ho => ho)
          (fun _ _ _ => rfl) (fun _ _ => rfl)
          (fun hC _ _ _ h => by
            have hne : 1 - s ≠ p := fun heq => hp (heq ▸ hC)
            simpa only [sim', HComAndState.setAnd, Function.update_of_ne hne] using h)
          (fun hC hPast => corruptRecv_uSlot_isSome hInv hs hC hot hPast)
      recvSlot := fun s hr otId hot =>
        (hInv.recvSlot s hr otId hot).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl rfl
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ ho => ho) (fun _ _ => rfl) (fun _ _ hy => hy)
      corruptSenderIdle := hInv.corruptSenderIdle, corruptRecvIdle := hInv.corruptRecvIdle
      outOfRangeIdle := hInv.outOfRangeIdle }

private theorem runWith_simSyncCommit_sync {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (id : ℕ) :
    ∃ sim', ProbOracleComp.runWith (idealPureOracle C)
        (simSyncCommit C (cap κ) p id sim) ideal = PMF.pure (sim', ideal) ∧
      GoodInv C cap otCap κ sim' ideal track ∧
      (id < cap κ → ((sim'.simHCom.hcom.bank p).bits id).isSome =
        ((ideal.hcomAnd.hcom.bank p).bits id).isSome) := by
  unfold simSyncCommit
  by_cases hC : p ∈ C
  · simp only [hC, decide_true, Bool.true_or, ↓reduceIte]
    exact ⟨sim, ProbOracleComp.runWith_pure _ _ _, hInv, fun hid => by
      rw [(hInv.bankRel p).corruptBits hC id hid]⟩
  · by_cases hid : id < cap κ
    · by_cases hSome : ((sim.simHCom.hcom.bank p).bits id).isSome = true
      · simp only [hC, decide_false, Bool.false_or, hid, decide_true, Bool.not_true, hSome,
          ↓reduceIte]
        exact ⟨sim, ProbOracleComp.runWith_pure _ _ _, hInv, fun _ => by
          rw [hSome, (hInv.bankRel p).honestBitsSub hC id hid hSome]⟩
      · have hNone : (sim.simHCom.hcom.bank p).bits id = none :=
          Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr hSome))
        simp only [hC, decide_false, Bool.false_or, hid, decide_true, Bool.not_true, hNone,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ComOTState.stepBackdoor,
          HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
          Function.update_eq_self, ProbOracleComp.runWith_pure]
        by_cases hIdS : ((ideal.hcomAnd.hcom.bank p).bits id).isSome = true
        · simp only [hIdS, ↓reduceIte, Option.map_some, HComOutput.toAnd]
          refine ⟨sim.commitSlot p id false, rfl,
            goodInv_commitSlot_user hInv hC hid hNone hIdS, fun _ => ?_⟩
          simp [ComOTSimState.commitSlot, ComOTSimState.setBank]
        · have hIdF : ((ideal.hcomAnd.hcom.bank p).bits id).isSome = false :=
            Bool.eq_false_iff.mpr hIdS
          simp only [hIdF, Bool.false_eq_true, ↓reduceIte]
          cases (ideal.hcomAnd.hcom.bank p).aborted <;>
            exact ⟨sim, by simp [HComOutput.toAnd], hInv, fun _ => by simp [hNone]⟩
    · refine ⟨sim, ?_, hInv, fun h => absurd h hid⟩
      simp only [hC, decide_false, Bool.false_or, hid, decide_false, Bool.not_false, Bool.true_or,
        ↓reduceIte, ProbOracleComp.runWith_pure]

private theorem runWith_simSyncOpen_sync {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (ids : List ℕ) :
    ∃ sim', ProbOracleComp.runWith (idealPureOracle C)
        (simSyncOpen C (cap κ) p ids sim) ideal = PMF.pure (sim', ideal) ∧
      GoodInv C cap otCap κ sim' ideal track ∧
      (ids.all (· < cap κ) = true → ((sim'.simHCom.hcom.bank p).opened ids).isSome =
        ((ideal.hcomAnd.hcom.bank p).opened ids).isSome) := by
  unfold simSyncOpen
  by_cases hC : p ∈ C
  · simp only [hC, decide_true, Bool.true_or, ↓reduceIte]
    exact ⟨sim, ProbOracleComp.runWith_pure _ _ _, hInv, fun hids => by
      rw [(hInv.bankRel p).corruptOpened hC ids hids]⟩
  · by_cases hids : ids.all (· < cap κ) = true
    · by_cases hSome : ((sim.simHCom.hcom.bank p).opened ids).isSome = true
      · simp only [hC, decide_false, Bool.false_or, hids, Bool.not_true, hSome, ↓reduceIte]
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hSome
        have hIdv := (hInv.bankRel p).honestOpenedSub hC ids v hids hv
        exact ⟨sim, ProbOracleComp.runWith_pure _ _ _, hInv, fun _ => by simp [hv, hIdv]⟩
      · have hNone : (sim.simHCom.hcom.bank p).opened ids = none :=
          Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr hSome))
        simp only [hC, decide_false, Bool.false_or, hids, Bool.not_true, hNone, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte]
        rw [ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ComOTState.stepBackdoor,
          HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
          Function.update_eq_self, ProbOracleComp.runWith_pure]
        cases hop : (ideal.hcomAnd.hcom.bank p).opened ids with
        | some v =>
          refine ⟨sim.openSlot p ids v, by simp [HComOutput.toAnd],
            goodInv_openSlot_user hInv hC hids hop, fun _ => ?_⟩
          simp [ComOTSimState.openSlot, ComOTSimState.setBank]
        | none =>
          cases (ideal.hcomAnd.hcom.bank p).aborted <;>
            exact ⟨sim, by simp [HComOutput.toAnd], hInv, fun _ => by simp [hNone]⟩
    · have hF : ids.all (· < cap κ) = false := Bool.eq_false_iff.mpr hids
      refine ⟨sim, ?_, hInv, fun h => by rw [hF] at h; cases h⟩
      simp only [hC, decide_false, Bool.false_or, hF, Bool.not_false, Bool.true_or, ↓reduceIte,
        ProbOracleComp.runWith_pure]

private theorem runWith_simSyncAnd_sync {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (idD : ℕ) :
    ∃ sim', ProbOracleComp.runWith (idealPureOracle C)
        (simSyncAnd C (cap κ) p idD sim) ideal = PMF.pure (sim', ideal) ∧
      GoodInv C cap otCap κ sim' ideal track ∧
      (p ∉ C → idD < cap κ → sim'.simHCom.andSlots p idD = ideal.hcomAnd.andSlots p idD) := by
  unfold simSyncAnd
  by_cases hC : p ∈ C
  · refine ⟨sim, ?_, hInv, fun hNC => absurd hC hNC⟩
    simp only [hC, decide_true, Bool.true_or, ↓reduceIte, ProbOracleComp.runWith_pure]
  · by_cases hidD : idD < cap κ
    · have hAU := (hInv.bankRel p).honestAndUser hC idD hidD
      cases hSim : sim.simHCom.andSlots p idD with
      | idle =>
        simp only [hC, decide_false, Bool.false_or, hidD, decide_true, Bool.not_true,
          ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ComOTState.stepBackdoor,
          HComAndState.stepBackdoor, ProbOracleComp.runWith_pure]
        cases hId : ideal.hcomAnd.andSlots p idD with
        | pending a b =>
          refine ⟨_, rfl, goodInv_setAnd_user hInv hC hId, fun _ _ => ?_⟩
          simp [HComAndState.setAnd]
        | verified a b => exact absurd ((hAU.1 a b).mpr hId) (by rw [hSim]; simp)
        | aborted => exact absurd (hAU.2.1.mpr hId) (by rw [hSim]; simp)
        | idle =>
          cases (ideal.hcomAnd.hcom.bank p).aborted <;>
            exact ⟨sim, by simp, hInv, fun _ _ => hSim⟩
      | pending a b =>
        refine ⟨sim, ?_, hInv, fun _ _ => by rw [hSim, hAU.2.2 a b hSim]⟩
        simp only [hC, decide_false, Bool.false_or, hidD, decide_true, Bool.not_true,
          ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte,
          ProbOracleComp.runWith_pure]
      | verified a b =>
        refine ⟨sim, ?_, hInv, fun _ _ => by rw [hSim, (hAU.1 a b).mp hSim]⟩
        simp only [hC, decide_false, Bool.false_or, hidD, decide_true, Bool.not_true,
          ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte,
          ProbOracleComp.runWith_pure]
      | aborted =>
        refine ⟨sim, ?_, hInv, fun _ _ => by rw [hSim, hAU.2.1.mp hSim]⟩
        simp only [hC, decide_false, Bool.false_or, hidD, decide_true, Bool.not_true,
          ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte,
          ProbOracleComp.runWith_pure]
    · refine ⟨sim, ?_, hInv, fun _ h => absurd h hidD⟩
      simp only [hC, decide_false, Bool.false_or, hidD, decide_false, Bool.not_false, Bool.true_or,
        ↓reduceIte, ProbOracleComp.runWith_pure]

private theorem senderSlotInv_activateSender {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS0 : SenderSlotInv C c oc κ sender otId sim ideal track) {sub : ComOTSenderSub}
    (hNone : sim.simSenderAnn sender otId = none)
    (hSub : (ideal.otSlots sender otId).senderSub = some sub) :
    let s' : ComOTSimState :=
      { sim with
        simSenderAnn := Function.update sim.simSenderAnn sender
          (Function.update (sim.simSenderAnn sender) otId (some sub)) }
    let d : SimSenderData := { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut }
    SenderSlotInv C c oc κ sender otId (s'.setSender sender otId (.rotSend d 0)) ideal track := by
  intro s' d
  have hIdle0 : sim.simSender sender otId = .idle := hS0.idleIff.mpr hNone
  have hDoneF : (ideal.otSlots sender otId).senderDelivered = false :=
    Bool.eq_false_iff.mpr fun hd => by
      obtain ⟨rSub, hrSub⟩ := Option.isSome_iff_exists.mp (hS0.delHasSub hd).2
      have := (hS0.doneIff rSub.slotC sub.slotOut).mpr ⟨hd, ⟨sub, hSub, rfl⟩, ⟨rSub, hrSub, rfl⟩⟩
      rw [hIdle0] at this; cases this
  have hAbF : (ideal.otSlots sender otId).senderAborted = false :=
    Bool.eq_false_iff.mpr fun ha => by
      have := hS0.abortedIff.mpr ha; rw [hIdle0] at this; cases this
  have hCoin0 : (track sender otId).sOpenedCoin = 0 := by simpa [hIdle0] using hS0.sOpenedCoinEq
  have hAl1 : (track sender otId).sOpenedAlign = 1 := by simpa [hIdle0] using hS0.sOpenedAlignEq
  have hEF : (track sender otId).sOpenedE = false := by simpa [hIdle0] using hS0.sOpenedEEq
  refine
    { annMatch := fun sub' h => by
        simp only [ComOTSimState.setSender, s', Function.update_self, Option.some.injEq] at h
        subst h; exact ⟨hSub, hS0.idealSubValid sub hSub⟩
      idealSubValid := hS0.idealSubValid
      idleIff := by simp [ComOTSimState.setSender, s']
      dataSub := fun d' hd' => by
        simp only [ComOTSimState.setSender, Function.update_self, SimSenderPhase.data?,
          Option.some.injEq] at hd'
        subst hd'; exact hSub
      doneIff := fun _ _ => by simp [ComOTSimState.setSender, hDoneF]
      delHasSub := hS0.delHasSub
      abortedIff := by simp [ComOTSimState.setSender, hAbF]
      notBothDoneAborted := hS0.notBothDoneAborted
      idxBounds := by simp [ComOTSimState.setSender, numRots_pos κ]
      sOpenedCoinEq := by simp [ComOTSimState.setSender, hCoin0]
      sOpenedAlignEq := by simp [ComOTSimState.setSender, hAl1]
      sOpenedEEq := by simp [ComOTSimState.setSender, hEF]
      sAlignZero := hS0.sAlignZero
      trackDataMatch := fun d' hd' => by
        simp only [ComOTSimState.setSender, Function.update_self, SimSenderPhase.data?,
          Option.some.injEq] at hd'
        subst hd'
        exact ⟨fun _ h => by omega,
          fun _ h => by simp [ComOTSimState.setSender, SimSenderPhase.stage] at h,
          fun _ h => by simp [ComOTSimState.setSender, SimSenderPhase.stage] at h,
          rfl, rfl, hS0.sAlignZero.1, hS0.sAlignZero.2, fun _ h1 h2 => by omega⟩
      waitFinalMatch := fun _ _ _ _ h => by simp [ComOTSimState.setSender] at h
      noEscapeRecv := hS0.noEscapeRecv
      afterWaitRecvRot := fun _ _ _ _ _ _ h => by
        rcases h with h | h
        · simp [ComOTSimState.setSender, SimSenderPhase.stage] at h
        · omega
      rFailedAnyWitness := hS0.rFailedAnyWitness
      corruptRecvDeltaOpened := hS0.corruptRecvDeltaOpened, pivotValid := hS0.pivotValid
      corruptRecvCoinOpenTrack := hS0.corruptRecvCoinOpenTrack
      corruptRecvAudPassed := fun _ _ _ h => by
        simp [ComOTSimState.setSender, SimSenderPhase.stage] at h
      corruptRecvNoFailAfterAudit := fun _ h => by
        simp [ComOTSimState.setSender, SimSenderPhase.stage] at h
      corruptRecvVerZ := fun _ _ _ _ hj => by simp [ComOTSimState.setSender, senderVerZLim] at hj
      corruptRecvAlignMatch := fun _ _ _ _ h1 h2 => by omega
      corruptRecvVerCirc := fun _ _ _ _ _ hg => by
        simp [ComOTSimState.setSender, senderVerCircLim] at hg
      corruptRecvNoEarlySub := fun hC _ =>
        hS0.corruptRecvNoEarlySub hC (by simp [hIdle0, SimSenderPhase.stage])
      honestAudOpened := hS0.honestAudOpened, honestCSOpenDom := hS0.honestCSOpenDom
      honestCRSync := fun _ _ _ h => by simp [ComOTSimState.setSender, SimSenderPhase.stage] at h
      noEarlyEOpen := fun surv0 delta0 br sl hsl _ =>
        hS0.noEarlyEOpen surv0 delta0 br sl hsl (by simp [hIdle0, SimSenderPhase.stage])
      honestEOpened := fun _ _ _ _ h => by simp [ComOTSimState.setSender] at h
      honestAlignOpenDom := hS0.honestAlignOpenDom
      honestEOpenDom := hS0.honestEOpenDom }

private theorem goodInv_activateSender {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {sub : ComOTSenderSub}
    (hNone : sim.simSenderAnn sender otId = none)
    (hSub : (ideal.otSlots sender otId).senderSub = some sub) :
    let s' : ComOTSimState :=
      { sim with
        simSenderAnn := Function.update sim.simSenderAnn sender
          (Function.update (sim.simSenderAnn sender) otId (some sub)) }
    let d : SimSenderData := { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut }
    GoodInv C cap otCap κ (s'.setSender sender otId (.rotSend d 0)) ideal track := by
  intro s' d
  let sim' := s'.setSender sender otId (.rotSend d 0)
  have hIdle0 := (hInv.senderSlot sender hs otId hot).idleIff.mpr hNone
  have hPhNe (s1 ot1) (hne : s1 ≠ sender ∨ ot1 ≠ otId) :
      sim'.simSender s1 ot1 = sim.simSender s1 ot1 :=
    update₂_of_ne sim.simSender sender s1 otId ot1 _ hne
  have hAnnNe (s1 ot1) (hne : s1 ≠ sender ∨ ot1 ≠ otId) :
      sim'.simSenderAnn s1 ot1 = sim.simSenderAnn s1 ot1 :=
    update₂_of_ne sim.simSenderAnn sender s1 otId ot1 _ hne
  refine
    { otCapEq := hInv.otCapEq
      bankRel := fun q => by
        by_cases hqs : q = sender
        · subst hqs; have hb := hInv.bankRel q
          exact { hb with
            honestScratchBits := fun hqC id hge hlt exp hexp => by
              by_cases hotEq : slotOTId (cap κ) κ id = otId
              · have hocc : scratchOcc κ (sim'.simSender q otId) (sim.simRecv (1 - q) otId)
                    (slotOff (cap κ) κ id) =
                    scratchOcc κ (sim.simSender q otId) (sim.simRecv (1 - q) otId)
                      (slotOff (cap κ) κ id) := by
                  simp only [sim', ComOTSimState.setSender, Function.update_self, scratchOcc,
                    hIdle0, senderRotLim, senderCSLim]
                rw [hotEq] at hexp
                change scratchOcc κ (sim'.simSender q otId) (sim.simRecv (1 - q) otId)
                  (slotOff (cap κ) κ id) = some exp at hexp
                rw [hocc, ← hotEq] at hexp
                exact hb.honestScratchBits hqC id hge hlt exp hexp
              · rw [hPhNe _ _ (Or.inr hotEq)] at hexp
                exact hb.honestScratchBits hqC id hge hlt exp hexp }
        · exact (hInv.bankRel q).congr rfl rfl rfl rfl (funext fun _ => hPhNe _ _ (Or.inl hqs)) rfl
      fotRel :=
        { hInv.fotRel with
          honestSenderInRange := fun dir hdir sid h1 h2 h3 hab => by
            by_cases hEq : dir = sender ∧ sid.otId = otId
            · rcases hEq with ⟨rfl, hEq2⟩
              simp only [ComOTSimState.setSender, hEq2, Function.update_self, senderRotLim]
              simpa only [hEq2, hIdle0, senderRotLim] using
                hInv.fotRel.honestSenderInRange dir hdir sid h1 h2 h3 (by simp [hEq2, hIdle0])
            · have hne : dir ≠ sender ∨ sid.otId ≠ otId := by tauto
              rw [hPhNe _ _ hne] at hab ⊢
              exact hInv.fotRel.honestSenderInRange dir hdir sid h1 h2 h3 hab }
      senderSlot := fun s1 hs1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact senderSlotInv_activateSender (hInv.senderSlot s1 hs1 ot1 hot1) hNone hSub
        · have hne : s1 ≠ sender ∨ ot1 ≠ otId := by tauto
          exact (hInv.senderSlot s1 hs1 ot1 hot1).of_bank_monotone (hPhNe _ _ hne) (hAnnNe _ _ hne)
            rfl rfl (fun _ _ _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ _ _ ho => ho) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs1 hC hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩; have hR1 := hInv.recvSlot s1 hr1 ot1 hot1
          exact { hR1 with honestPairSync := fun hNC dR hdR pIdx hpIdx =>
            ⟨(hR1.honestPairSync hNC dR hdR pIdx hpIdx).1,
             (hR1.honestPairSync hNC dR hdR pIdx hpIdx).2.1,
             fun _ _ hst => by simp [ComOTSimState.setSender, SimSenderPhase.stage] at hst⟩ }
        · have hne : s1 ≠ sender ∨ ot1 ≠ otId := by tauto
          exact (hInv.recvSlot s1 hr1 ot1 hot1).of_bank_monotone rfl rfl (hPhNe _ _ hne) rfl
            (fun _ _ _ _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ ho => ho)
            (fun _ _ => rfl) (fun _ _ hy => hy)
      corruptSenderIdle := fun s1 hC ot1 => by
        have hne : s1 ≠ sender := fun h => hs (h ▸ hC)
        rw [hPhNe _ _ (Or.inl hne), hAnnNe _ _ (Or.inl hne)]
        exact hInv.corruptSenderIdle s1 hC ot1
      corruptRecvIdle := hInv.corruptRecvIdle
      outOfRangeIdle := fun s1 ot1 hge => by
        have ho := hInv.outOfRangeIdle s1 ot1 hge
        rw [hPhNe _ _ (Or.inr (by omega)), hAnnNe _ _ (Or.inr (by omega))]; exact ho }

private theorem recvSlotInv_activateRecv {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hR0 : RecvSlotInv C c oc κ sender otId sim ideal track) {sub : ComOTRecvSub}
    (hNone : sim.simRecvAnn sender otId = none)
    (hSub : (ideal.otSlots sender otId).recvSub = some sub) :
    let s' : ComOTSimState :=
      { sim with
        simRecvAnn := Function.update sim.simRecvAnn sender
          (Function.update (sim.simRecvAnn sender) otId (some sub)) }
    let d : SimRecvData := { slotC := sub.slotC, slotOut := sub.slotOut }
    RecvSlotInv C c oc κ sender otId (s'.setRecv sender otId (.rotChoose d 0)) ideal track := by
  intro s' d
  have hIdle0 : sim.simRecv sender otId = .idle := hR0.idleIff.mpr hNone
  have hDoneF : (ideal.otSlots sender otId).recvDelivered = false := by
    cases hd : (ideal.otSlots sender otId).recvDelivered
    · rfl
    · exfalso
      obtain ⟨sSub, hsSub⟩ := Option.isSome_iff_exists.mp (hR0.delHasSub hd).1
      have := (hR0.doneIff sSub.slot0 sSub.slot1 sub.slotOut).mpr
        ⟨hd, ⟨sSub, hsSub, rfl, rfl⟩, ⟨sub, hSub, rfl⟩⟩
      rw [hIdle0] at this; cases this
  have hAbF : (ideal.otSlots sender otId).recvAborted = false := by
    cases ha : (ideal.otSlots sender otId).recvAborted
    · rfl
    · exfalso; have := hR0.abortedIff.mpr ha; rw [hIdle0] at this; cases this
  have hCoin0 : (track sender otId).rCoinSent = 0 := by simpa [hIdle0] using hR0.rCoinSentEq
  have hDel0 : (track sender otId).rOpenedDelta = 0 := by simpa [hIdle0] using hR0.rOpenedDeltaEq
  have hDF : (track sender otId).rOpenedD = false := by simpa [hIdle0] using hR0.rOpenedDEq
  refine
    { annMatch := fun sub' h => by
        simp only [ComOTSimState.setRecv, s', Function.update_self, Option.some.injEq] at h
        subst h; exact ⟨hSub, hR0.idealSubValid sub hSub⟩
      idealSubValid := hR0.idealSubValid
      idleIff := by simp [ComOTSimState.setRecv, s']
      dataSub := fun d' hd' => by
        simp only [ComOTSimState.setRecv, Function.update_self, SimRecvPhase.data?,
          Option.some.injEq] at hd'
        subst hd'; exact hSub
      doneIff := fun _ _ _ => by simp [ComOTSimState.setRecv, hDoneF]
      doneHasOut := fun _ _ _ h => by simp [ComOTSimState.setRecv] at h
      delHasSub := hR0.delHasSub
      abortedIff := by simp [ComOTSimState.setRecv, hAbF]
      notBothDoneAborted := hR0.notBothDoneAborted
      idxBounds := by simp [ComOTSimState.setRecv, numRots_pos κ]
      rCoinSentEq := by simp [ComOTSimState.setRecv, hCoin0]
      rAuditedEq := fun hNC => by
        have hA0 : (track sender otId).rAudited = 0 := by simpa [hIdle0] using hR0.rAuditedEq hNC
        simp [ComOTSimState.setRecv, hA0]
      rOpenedDeltaEq := by simp [ComOTSimState.setRecv, hDel0]
      rOpenedDEq := by simp [ComOTSimState.setRecv, hDF]
      rAlignZero := hR0.rAlignZero, sentCoinRDom := hR0.sentCoinRDom
      trackDataMatch := fun d' hd' => by
        simp only [ComOTSimState.setRecv, Function.update_self, SimRecvPhase.data?,
          Option.some.injEq] at hd'
        subst hd'
        exact ⟨fun _ h => by omega, fun _ _ h => by omega,
          fun _ h => by simp [ComOTSimState.setRecv, SimRecvPhase.stage] at h,
          fun _ h => by omega, hR0.rAlignZero.1, hR0.rAlignZero.2,
          fun _ _ h => by simp [ComOTSimState.setRecv, SimRecvPhase.stage] at h,
          fun h => by simp [ComOTSimState.setRecv] at h⟩
      noEscapeSend := hR0.noEscapeSend
      afterRotRecv := fun _ _ _ _ _ h => by
        rcases h with h | h
        · simp [ComOTSimState.setRecv, SimRecvPhase.stage] at h
        · omega
      recvScratchHasSender := hR0.recvScratchHasSender
      afterWaitCoinS := fun _ _ _ _ _ h => by
        rcases h with h | h
        · simp [ComOTSimState.setRecv, SimRecvPhase.stage] at h
        · omega
      corruptSendCoinTrack := hR0.corruptSendCoinTrack
      sFailedAnyWitness := hR0.sFailedAnyWitness
      corruptSendAudPassed := fun _ _ _ h => by
        simp [ComOTSimState.setRecv, SimRecvPhase.stage] at h
      corruptSendNoFailAfterAudit := fun _ h => by
        simp [ComOTSimState.setRecv, SimRecvPhase.stage] at h
      corruptSenderNoEarlySub := fun hC _ =>
        hR0.corruptSenderNoEarlySub hC (by simp [hIdle0, SimRecvPhase.stage])
      honestPairSync := fun _ _ _ _ h => by simp [ComOTSimState.setRecv, SimRecvPhase.stage] at h
      rDeltaOpened := hR0.rDeltaOpened
      rDBitOpened := fun h => by simp [hDF] at h
      noEarlyFinalOpen := fun sOut sC e0 e1 hlt _ =>
        hR0.noEarlyFinalOpen sOut sC e0 e1 hlt
          (Or.inl fun _ _ _ h => by rw [hIdle0] at h; cases h)
      rDeltaOpenDom := hR0.rDeltaOpenDom, rDOpenDom := hR0.rDOpenDom }

private theorem goodInv_activateRecv {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {sub : ComOTRecvSub}
    (hNone : sim.simRecvAnn sender otId = none)
    (hSub : (ideal.otSlots sender otId).recvSub = some sub) :
    let s' : ComOTSimState :=
      { sim with
        simRecvAnn := Function.update sim.simRecvAnn sender
          (Function.update (sim.simRecvAnn sender) otId (some sub)) }
    let d : SimRecvData := { slotC := sub.slotC, slotOut := sub.slotOut }
    GoodInv C cap otCap κ (s'.setRecv sender otId (.rotChoose d 0)) ideal track := by
  intro s' d
  let sim' := s'.setRecv sender otId (.rotChoose d 0)
  have hIdle0 : sim.simRecv sender otId = .idle :=
    (hInv.recvSlot sender hr otId hot).idleIff.mpr hNone
  have hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simRecv s1 ot1 = sim.simRecv s1 ot1 :=
    fun s1 ot1 hne => update₂_of_ne sim.simRecv sender s1 otId ot1 _ hne
  have hAnnNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId →
      sim'.simRecvAnn s1 ot1 = sim.simRecvAnn s1 ot1 :=
    fun s1 ot1 hne => update₂_of_ne sim.simRecvAnn sender s1 otId ot1 _ hne
  refine
    { otCapEq := hInv.otCapEq
      bankRel := fun q => by
        by_cases hqr : 1 - q = sender
        · have hb := hInv.bankRel q
          exact { hb with
            honestScratchBits := fun hqC id hge hlt exp hexp => by
              by_cases hotEq : slotOTId (cap κ) κ id = otId
              · have hocc : scratchOcc κ (sim.simSender q otId) (sim'.simRecv sender otId)
                    (slotOff (cap κ) κ id) =
                    scratchOcc κ (sim.simSender q otId) (sim.simRecv sender otId)
                      (slotOff (cap κ) κ id) := by
                  simp only [sim', ComOTSimState.setRecv, Function.update_self, scratchOcc,
                    hIdle0, recvBLim, recvYLim, recvULim, recvWireLim]
                rw [hqr, hotEq] at hexp
                change scratchOcc κ (sim.simSender q otId) (sim'.simRecv sender otId)
                  (slotOff (cap κ) κ id) = some exp at hexp
                rw [hocc, ← hotEq, ← hqr] at hexp
                exact hb.honestScratchBits hqC id hge hlt exp hexp
              · rw [hPhNe _ _ (Or.inr hotEq)] at hexp
                exact hb.honestScratchBits hqC id hge hlt exp hexp }
        · exact (hInv.bankRel q).congr rfl rfl rfl rfl rfl (funext fun _ => hPhNe _ _ (Or.inl hqr))
      fotRel :=
        { hInv.fotRel with
          honestRecvInRange := fun dir hdir sid h1 h2 h3 hab => by
            by_cases hEq : dir = sender ∧ sid.otId = otId
            · rcases hEq with ⟨rfl, hEq2⟩
              simp only [ComOTSimState.setRecv, hEq2, Function.update_self, recvBLim]
              simpa only [hEq2, hIdle0, recvBLim] using
                hInv.fotRel.honestRecvInRange dir hdir sid h1 h2 h3 (by simp [hEq2, hIdle0])
            · have hne : dir ≠ sender ∨ sid.otId ≠ otId := by tauto
              rw [hPhNe _ _ hne] at hab ⊢
              exact hInv.fotRel.honestRecvInRange dir hdir sid h1 h2 h3 hab }
      senderSlot := fun s1 hs1 ot1 hot1 =>
        (hInv.senderSlot s1 hs1 ot1 hot1).of_bank_monotone rfl rfl rfl rfl (fun _ _ _ => rfl) rfl
          rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ ho => ho)
          (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h)
          (fun hC hPast => corruptRecv_uSlot_isSome hInv hs1 hC hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact recvSlotInv_activateRecv (hInv.recvSlot s1 hr1 ot1 hot1) hNone hSub
        · have hne : s1 ≠ sender ∨ ot1 ≠ otId := by tauto
          exact (hInv.recvSlot s1 hr1 ot1 hot1).of_bank_monotone (hPhNe _ _ hne) (hAnnNe _ _ hne)
            rfl rfl (fun _ _ _ _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ _ ho => ho) (fun _ _ => rfl) (fun _ _ hy => hy)
      corruptSenderIdle := hInv.corruptSenderIdle
      corruptRecvIdle := fun s1 hC ot1 => by
        have hne : s1 ≠ sender := fun h => hr (h ▸ hC)
        have ho := hInv.corruptRecvIdle s1 hC ot1
        rw [hPhNe _ _ (Or.inl hne), hAnnNe _ _ (Or.inl hne)]; exact ho
      outOfRangeIdle := fun s1 ot1 hge => by
        have ho := hInv.outOfRangeIdle s1 ot1 hge
        rw [hPhNe _ _ (Or.inr (by omega)), hAnnNe _ _ (Or.inr (by omega))]; exact ho }

/-- Sender-half state update performed by `simSyncOT` when `otId < otCap κ`. -/
private def simSyncOTStepS (C : Finset (Fin 2)) (sender : Fin 2) (otId : ℕ)
    (sim : ComOTSimState) (ideal : ComOTState) : ComOTSimState :=
  if (decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone) = true then
    match (ideal.otSlots sender otId).senderSub with
    | some sub =>
      let s' : ComOTSimState := { sim with
        simSenderAnn := Function.update sim.simSenderAnn sender
          (Function.update (sim.simSenderAnn sender) otId (some sub)) }
      let d : SimSenderData := { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut }
      match s'.simSender sender otId with
      | .idle => s'.setSender sender otId (.rotSend d 0)
      | _ => s'
    | none => sim
  else sim

private theorem runWith_simSyncOT {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (sender : Fin 2) (otId : ℕ) :
    ∃ sim', ProbOracleComp.runWith (idealPureOracle C)
        (simSyncOT C (otCap κ) sender otId sim) ideal = PMF.pure (sim', ideal) ∧
      GoodInv C cap otCap κ sim' ideal track := by
  unfold simSyncOT; dsimp only
  by_cases h : (!decide (otId < otCap κ) ||
      !(decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone) &&
        !(decide (1 - sender ∉ C) && (sim.simRecvAnn sender otId).isNone)) = true
  · simp only [h, ↓reduceIte]; exact ⟨sim, ProbOracleComp.runWith_pure _ _ _, hInv⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not] at h
    obtain ⟨hot, _⟩ := h
    rw [ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
    simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ComOTState.stepBackdoor,
      ComOTSlotState.status, ProbOracleComp.runWith_pure]
    let stepS := simSyncOTStepS C sender otId sim ideal
    have hInv1 : GoodInv C cap otCap κ stepS ideal track := by
      dsimp only [stepS, simSyncOTStepS]
      by_cases hneedS : (decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone) = true
      · simp only [hneedS, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hneedS
        cases hSub : (ideal.otSlots sender otId).senderSub with
        | none => exact hInv
        | some sub =>
          have hIdle := (hInv.senderSlot sender hneedS.1 otId hot).idleIff.mpr hneedS.2
          simpa [hIdle] using goodInv_activateSender hInv hneedS.1 hot hneedS.2 hSub
      · simp only [hneedS, Bool.false_eq_true, ↓reduceIte]; exact hInv
    have hRecAnn : stepS.simRecvAnn sender otId = sim.simRecvAnn sender otId := by
      dsimp only [stepS, simSyncOTStepS]
      by_cases hS : (decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone) = true
      · simp only [hS, ↓reduceIte]; cases (ideal.otSlots sender otId).senderSub with
        | none => rfl
        | some _ => cases sim.simSender sender otId <;> rfl
      · simp only [hS, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    change GoodInv C cap otCap κ
      (if (decide (1 - sender ∉ C) && (sim.simRecvAnn sender otId).isNone) = true then
      match (ideal.otSlots sender otId).recvSub with
      | some sub =>
        let s' : ComOTSimState := { stepS with
          simRecvAnn := Function.update stepS.simRecvAnn sender
            (Function.update (stepS.simRecvAnn sender) otId (some sub)) }
        let d : SimRecvData := { slotC := sub.slotC, slotOut := sub.slotOut }
        match s'.simRecv sender otId with
        | .idle => s'.setRecv sender otId (.rotChoose d 0)
        | _ => s'
      | none => stepS else stepS) ideal track
    by_cases hneedR : (decide (1 - sender ∉ C) && (sim.simRecvAnn sender otId).isNone) = true
    · simp only [hneedR, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hneedR
      cases hSub : (ideal.otSlots sender otId).recvSub with
      | none => exact hInv1
      | some sub =>
        have hNone1 : stepS.simRecvAnn sender otId = none := hRecAnn.trans hneedR.2
        have hIdle := (hInv1.recvSlot sender hneedR.1 otId hot).idleIff.mpr hNone1
        simpa [hIdle] using goodInv_activateRecv hInv1 hneedR.1 hot hNone1 hSub
    · simp only [hneedR, Bool.false_eq_true, ↓reduceIte]; exact hInv1

private theorem midInv_escaped_step (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × ComOTInput) ⊕ RoutedNetQ 2 ComOTInput ComOTFullNetQ) (real : RealFlatState)
    (y : execSpec 2 ComOTInput ComOTOutput
        (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR) q ×
      (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle q).run
      (MidState.escaped real))).support) :
    midInv cap otCap κ C y.2 := by
  erw [Machine.closeEval_map, PMF.mem_support_map_iff] at hy
  obtain ⟨_, _, rfl⟩ := hy
  trivial

/-- `midInv` is preserved under top-level corrupt party-port queries `.inr (.inl (i, x))`. -/
theorem midInv_step_inr_inl (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : ComOTInput) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
      (.inr (.inl (i, x)))).run s)).support) :
    midInv cap otCap κ C y.2 := by
  cases s with
  | escaped real => exact midInv_escaped_step cap otCap κ C (.inr (.inl (i, x))) real y hy
  | good sim ideal track =>
    have hev : Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
        (.inr (.inl (i, x)))).run (MidState.good sim ideal track)) =
        PMF.pure (Sum.inl none, MidState.good sim ideal track) := by
      change Machine.closeEval (ProbOracleComp.sample _) = _
      erw [Machine.closeEval_sample, ProbComp.eval_bind, eval_runWithIdealPure]
      have hrun : ProbOracleComp.runWith (idealPureOracle C)
          (((comOTSim cap otCap κ C).handle (.inl (i, x))).run sim) ideal =
          PMF.pure ((Sum.inl none, sim), ideal) := by
        change ProbOracleComp.runWith (idealPureOracle C) (pure (Sum.inl none, sim)) ideal = _
        exact ProbOracleComp.runWith_pure _ _ _
      erw [hrun, PMF.pure_bind]
      simp only [shouldEscape, updateTrack, Bool.false_eq_true, ↓reduceIte]
      exact ProbComp.eval_pure _
    erw [hev, PMF.mem_support_pure_iff] at hy
    rw [hy]; exact hs

/-- Unified outer-step invariant dispatcher for `midInv` when `comOTSim` guards `nq` on
`party ∈ C` and otherwise runs `simBody`. -/
private theorem midInv_outer_party_step {cap otCap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (nq : ComOTNetQ) (party : Fin 2) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
      (.inr (.inr (.outer nq)))).run s)).support)
    (simBody : ComOTSimState → ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState))
    (hSim : ∀ st : ComOTSimState, ((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run st =
      (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
        (if party ∈ C then pure (.ack, st) else simBody st))
    (hCorEsc : ∀ sim track, party ∈ C →
      shouldEscape C (otCap κ) κ (.inr (.outer nq)) sim
        (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim track) = false ∧
      updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim track = track)
    (hHon : ∀ sim ideal track, GoodInv C cap otCap κ sim ideal track → party ∉ C →
        ∀ (rOut : ComOTNetR) (sim' : ComOTSimState) (ideal' : ComOTState),
      ((rOut, sim'), ideal') ∈
          (ProbOracleComp.runWith (idealPureOracle C) (simBody sim) ideal).support →
      shouldEscape C (otCap κ) κ (.inr (.outer nq)) sim
          (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim' track) = false →
      GoodInv C cap otCap κ sim' ideal'
        (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim' track)) :
    midInv cap otCap κ C y.2 := by
  cases s with
  | escaped real => exact midInv_escaped_step cap otCap κ C (.inr (.inr (.outer nq))) real y hy
  | good sim ideal track =>
    by_cases hC : party ∈ C
    · have hev : Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
          (.inr (.inr (.outer nq)))).run (.good sim ideal track)) =
          PMF.pure (.inr (.inl .ack), .good sim ideal track) := by
        change Machine.closeEval (ProbOracleComp.sample _) = _
        erw [Machine.closeEval_sample, ProbComp.eval_bind, eval_runWithIdealPure]
        have hr : ProbOracleComp.runWith (idealPureOracle C)
            (((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run sim) ideal =
            PMF.pure ((.inr (.inl .ack), sim), ideal) := by
          rw [hSim sim]
          simp only [hC, ↓reduceIte, map_pure]
          exact ProbOracleComp.runWith_pure _ _ _
        erw [hr, PMF.pure_bind]
        dsimp only
        obtain ⟨hE, hT⟩ := hCorEsc sim track hC
        rw [hE, hT]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ProbComp.eval_pure _
      erw [hev, PMF.mem_support_pure_iff] at hy
      rw [hy]
      exact hs
    · have hev : Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
          (.inr (.inr (.outer nq)))).run (.good sim ideal track)) =
          (ProbOracleComp.runWith (idealPureOracle C) (simBody sim) ideal).bind fun x =>
            let tr' := updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim x.fst.snd track
            ProbComp.eval (if shouldEscape C (otCap κ) κ (.inr (.outer nq)) sim tr' then
              ProbComp.uniform (FullTape (otCap κ) κ) >>= fun τ =>
                pure (.inr (.inl x.fst.fst),
                  MidState.escaped (realOf C (cap κ) (otCap κ) κ x.fst.snd x.snd tr' τ))
            else pure (.inr (.inl x.fst.fst), MidState.good x.fst.snd x.snd tr')) := by
        change Machine.closeEval (ProbOracleComp.sample _) = _
        erw [Machine.closeEval_sample, ProbComp.eval_bind, eval_runWithIdealPure]
        have hm : (((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run sim) =
            (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
              simBody sim := by
                rw [hSim sim]
                simp only [hC, ↓reduceIte]
                rfl
        erw [hm, ProbOracleComp.runWith_map, PMF.bind_map]
        rfl
      erw [hev, PMF.mem_support_bind_iff] at hy
      obtain ⟨⟨⟨rOut, sim'⟩, ideal'⟩, hx, hy2⟩ := hy
      by_cases hEsc : shouldEscape C (otCap κ) κ (.inr (.outer nq)) sim
          (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim' track) = true
      · simp only [hEsc, ↓reduceIte] at hy2
        erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hy2
        obtain ⟨τ, _, hy3⟩ := hy2
        erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy3
        rw [hy3]
        trivial
      · have hEscF := Bool.eq_false_iff.mpr hEsc
        simp only [hEscF, Bool.false_eq_true, ↓reduceIte] at hy2
        erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy2
        rw [hy2]
        exact hHon sim ideal track hs hC rOut sim' ideal' hx hEscF

end Cslib.Crypto.Protocols.UC
