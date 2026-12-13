/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSub
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantFrame
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantParty
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantHCom
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSub
import CslibFrontier.Tactic.UpdateSimp

/-!
# Invariant Preservation: Shared Slot/Bank Helpers, Early Sender Phases, and `deliverCoinR`

This internal proof-support module provides reusable slot/list injectivity and disjointness
helpers (`isSenderList`, `isRecvList`, `of_other_open`, `BankRel.of_commit_scratch`,
`BankRel.of_open_scratch`), extended `simSyncOT` preservation, shared honest-sender abort,
pure-phase, and early-commit transition frames, preservation for early sender phases (`rotSend`,
`waitRecvRot`, `coinCommit`), and `midInv_step_deliverCoinR`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Phase/status and `MidTrack` micro-helpers -/

private theorem one_le_sOpenedAlign {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2} {ot : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim ideal track) :
    1 ≤ (track s ot).sOpenedAlign := by
  have hEq := hS.sOpenedAlignEq
  have hBd := hS.idxBounds
  have hM : 1 ≤ majWidth κ := by unfold majWidth; omega
  cases hph : sim.simSender s ot <;> simp only [hph] at hEq hBd <;> omega

private theorem SenderSlotInv.notDelivered_of_ne_done {C : Finset (Fin 2)} {c oc κ : ℕ}
    {s : Fin 2} {ot : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim ideal track)
    (hNe : ∀ sc sl, sim.simSender s ot ≠ .done sc sl) :
    (ideal.otSlots s ot).senderDelivered = false := by
  cases hd : (ideal.otSlots s ot).senderDelivered
  · rfl
  · exfalso
    obtain ⟨sSub, hsSub⟩ := Option.isSome_iff_exists.mp (hS.delHasSub hd).1
    obtain ⟨rSub, hrSub⟩ := Option.isSome_iff_exists.mp (hS.delHasSub hd).2
    exact hNe rSub.slotC sSub.slotOut
      ((hS.doneIff rSub.slotC sSub.slotOut).mpr ⟨hd, ⟨sSub, hsSub, rfl⟩, ⟨rSub, hrSub, rfl⟩⟩)

private theorem SenderSlotInv.notAborted_of_ne_aborted {C : Finset (Fin 2)} {c oc κ : ℕ}
    {s : Fin 2} {ot : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim ideal track)
    (hNe : sim.simSender s ot ≠ .aborted) :
    (ideal.otSlots s ot).senderAborted = false := by
  cases ha : (ideal.otSlots s ot).senderAborted
  · rfl
  · exact absurd (hS.abortedIff.mpr ha) hNe

private theorem SenderSlotInv.annSome_of_ne_idle {C : Finset (Fin 2)} {c oc κ : ℕ}
    {s : Fin 2} {ot : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim ideal track)
    (hNe : sim.simSender s ot ≠ .idle) :
    sim.simSenderAnn s ot ≠ none :=
  fun hn => hNe (hS.idleIff.mpr hn)

private theorem RecvSlotInv.notDelivered_of_ne_done {C : Finset (Fin 2)} {c oc κ : ℕ}
    {s : Fin 2} {ot : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hR : RecvSlotInv C c oc κ s ot sim ideal track)
    (hNe : ∀ s0 s1 sl, sim.simRecv s ot ≠ .done s0 s1 sl) :
    (ideal.otSlots s ot).recvDelivered = false := by
  cases hd : (ideal.otSlots s ot).recvDelivered
  · rfl
  · exfalso
    obtain ⟨sSub, hsSub⟩ := Option.isSome_iff_exists.mp (hR.delHasSub hd).1
    obtain ⟨rSub, hrSub⟩ := Option.isSome_iff_exists.mp (hR.delHasSub hd).2
    exact hNe sSub.slot0 sSub.slot1 rSub.slotOut
      ((hR.doneIff sSub.slot0 sSub.slot1 rSub.slotOut).mpr
        ⟨hd, ⟨sSub, hsSub, rfl, rfl⟩, ⟨rSub, hrSub, rfl⟩⟩)

private theorem RecvSlotInv.notAborted_of_ne_aborted {C : Finset (Fin 2)} {c oc κ : ℕ}
    {s : Fin 2} {ot : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hR : RecvSlotInv C c oc κ s ot sim ideal track)
    (hNe : sim.simRecv s ot ≠ .aborted) :
    (ideal.otSlots s ot).recvAborted = false := by
  cases ha : (ideal.otSlots s ot).recvAborted
  · rfl
  · exact absurd (hR.abortedIff.mpr ha) hNe

private theorem RecvSlotInv.annSome_of_ne_idle {C : Finset (Fin 2)} {c oc κ : ℕ}
    {s : Fin 2} {ot : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hR : RecvSlotInv C c oc κ s ot sim ideal track)
    (hNe : sim.simRecv s ot ≠ .idle) :
    sim.simRecvAnn s ot ≠ none :=
  fun hn => hNe (hR.idleIff.mpr hn)

private theorem MidTrack.set_self_eq (track : MidTrack) (s : Fin 2) (ot : ℕ) :
    track.set s ot (track s ot) = track := by
  funext s' ot'
  unfold MidTrack.set
  by_cases hs : s' = s
  · subst hs; by_cases ho : ot' = ot <;> simp [ho]
  · simp [Function.update_of_ne hs]

private theorem MidTrack.set_ne (track : MidTrack) (s s' : Fin 2) (ot ot' : ℕ) (tr : SlotTrack)
    (hne : s' ≠ s ∨ ot' ≠ ot) : (track.set s ot tr) s' ot' = track s' ot' :=
  update₂_of_ne track s s' ot ot' tr hne

private theorem setSender_ne (sim : ComOTSimState) (s s' : Fin 2) (ot ot' : ℕ)
    (ph : SimSenderPhase) (hne : s' ≠ s ∨ ot' ≠ ot) :
    (sim.setSender s ot ph).simSender s' ot' = sim.simSender s' ot' :=
  update₂_of_ne sim.simSender s s' ot ot' ph hne

private theorem setRecv_ne (sim : ComOTSimState) (s s' : Fin 2) (ot ot' : ℕ)
    (ph : SimRecvPhase) (hne : s' ≠ s ∨ ot' ≠ ot) :
    (sim.setRecv s ot ph).simRecv s' ot' = sim.simRecv s' ot' :=
  update₂_of_ne sim.simRecv s s' ot ot' ph hne

private theorem setFOT_ne (sim : ComOTSimState) (d d' : Fin 2) (sid sid' : ComOTSid)
    (st : OTState Bool) (hne : d' ≠ d ∨ sid' ≠ sid) :
    (sim.setFOT d sid st).simFOT d' sid' = sim.simFOT d' sid' :=
  update₂_of_ne sim.simFOT d d' sid sid' (some st) hne

private theorem setOT_ne (ideal : ComOTState) (s s' : Fin 2) (ot ot' : ℕ) (st : ComOTSlotState)
    (hne : s' ≠ s ∨ ot' ≠ ot) : (ideal.setOT s ot st).otSlots s' ot' = ideal.otSlots s' ot' :=
  update₂_of_ne ideal.otSlots s s' ot ot' st hne

/-! ### Slot / opening-list injectivity and disjointness (`isSenderList` / `isRecvList`) -/

private theorem aSlot_inj {c κ ot1 ot2 j1 j2 k1 k2 : ℕ} {s1 s2 b1 b2 : Bool}
    (hj1 : j1 < majWidth κ) (hk1 : k1 < privRep κ) (hj2 : j2 < majWidth κ) (hk2 : k2 < privRep κ)
    (h : aSlot c κ ot1 j1 k1 s1 b1 = aSlot c κ ot2 j2 k2 s2 b2) :
    ot1 = ot2 ∧ j1 = j2 ∧ k1 = k2 ∧ s1 = s2 ∧ b1 = b2 := by
  have hr1 := rotIdx_lt hj1 hk1 s1
  have hr2 := rotIdx_lt hj2 hk2 s2
  unfold numRots at hr1 hr2
  have ho1 : 2 * rotIdx κ j1 k1 s1 + (if b1 then 1 else 0) < comOTStride κ := by
    unfold comOTStride; cases b1 <;> simp <;> omega
  have ho2 : 2 * rotIdx κ j2 k2 s2 + (if b2 then 1 else 0) < comOTStride κ := by
    unfold comOTStride; cases b2 <;> simp <;> omega
  have h' : otBase c κ ot1 + (2 * rotIdx κ j1 k1 s1 + if b1 then 1 else 0) =
      otBase c κ ot2 + (2 * rotIdx κ j2 k2 s2 + if b2 then 1 else 0) := by
    unfold aSlot a0Slot a1Slot at h; cases b1 <;> cases b2 <;> simp at h ⊢ <;> omega
  obtain ⟨hot, hoff⟩ := otBase_add_inj ho1 ho2 h'
  have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp at hoff ⊢ <;> omega
  subst hb
  have hrot : rotIdx κ j1 k1 s1 = rotIdx κ j2 k2 s2 := by cases b1 <;> simp at hoff <;> omega
  have hdec := congrArg (decodeRot κ) hrot
  rw [decodeRot_rotIdx hk1, decodeRot_rotIdx hk2] at hdec
  cases hdec
  exact ⟨hot, rfl, rfl, rfl, rfl⟩

private theorem cSSlot_inj {c κ ot1 ot2 j1 j2 k1 k2 : ℕ}
    (hj1 : j1 < majWidth κ) (hk1 : k1 < privRep κ) (hj2 : j2 < majWidth κ) (hk2 : k2 < privRep κ)
    (h : cSSlot c κ ot1 j1 k1 = cSSlot c κ ot2 j2 k2) :
    ot1 = ot2 ∧ j1 = j2 ∧ k1 = k2 := by
  have hp1 := pairIdx_lt hj1 hk1
  have hp2 := pairIdx_lt hj2 hk2
  have h' : otBase c κ ot1 + (4 * numPairs κ + pairIdx κ j1 k1) =
      otBase c κ ot2 + (4 * numPairs κ + pairIdx κ j2 k2) := by
    unfold cSSlot at h; omega
  have ho1 : 4 * numPairs κ + pairIdx κ j1 k1 < comOTStride κ := by unfold comOTStride; omega
  have ho2 : 4 * numPairs κ + pairIdx κ j2 k2 < comOTStride κ := by unfold comOTStride; omega
  obtain ⟨hot, hoff⟩ := otBase_add_inj ho1 ho2 h'
  have hp : pairIdx κ j1 k1 = pairIdx κ j2 k2 := by omega
  have hdec := congrArg (decodePair κ) hp
  rw [decodePair_pairIdx hk1, decodePair_pairIdx hk2] at hdec
  cases hdec
  exact ⟨hot, rfl, rfl⟩

private theorem blockASlots_inj {c κ ot1 ot2 j1 j2 : ℕ} {s1 s2 d1 d2 : ℕ → Bool} {br1 br2 : Bool}
    (hj1 : j1 < majWidth κ) (hj2 : j2 < majWidth κ)
    (h : blockASlots c κ ot1 s1 d1 br1 j1 = blockASlots c κ ot2 s2 d2 br2 j2) :
    ot1 = ot2 ∧ j1 = j2 ∧ ∀ k < privRep κ, s1 k = s2 k ∧ (d1 k ^^ br1) = (d2 k ^^ br2) := by
  have hElem : ∀ k (hk : k < privRep κ),
      aSlot c κ ot1 j1 k (s1 k) (d1 k ^^ br1) = aSlot c κ ot2 j2 k (s2 k) (d2 k ^^ br2) :=
    fun k hk => by
      have hget := congrArg (fun l : List ℕ => l[k]?) h
      simpa [blockASlots, hk] using hget
  have h0 := aSlot_inj hj1 (privRep_pos κ) hj2 (privRep_pos κ) (hElem 0 (privRep_pos κ))
  refine ⟨h0.1, h0.2.1, fun k hk => ?_⟩
  have hk' := aSlot_inj hj1 hk hj2 hk (hElem k hk)
  exact ⟨hk'.2.2.2.1, hk'.2.2.2.2⟩

private theorem alignList_inj {c κ ot1 ot2 j1 j2 : ℕ} {s1 s2 d1 d2 : ℕ → ℕ → Bool} {br1 br2 : Bool}
    (hj1 : j1 < majWidth κ) (hj2 : j2 < majWidth κ)
    (h : alignList c κ ot1 s1 d1 br1 j1 = alignList c κ ot2 s2 d2 br2 j2) :
    ot1 = ot2 ∧ j1 = j2 ∧ ∀ k < privRep κ,
      s1 0 k = s2 0 k ∧ s1 j1 k = s2 j1 k ∧
      (d1 0 k ^^ br1) = (d2 0 k ^^ br2) ∧ (d1 j1 k ^^ br1) = (d2 j1 k ^^ br2) := by
  unfold alignList at h
  have hlen : (blockASlots c κ ot1 (s1 j1) (d1 j1) br1 j1).length =
      (blockASlots c κ ot2 (s2 j2) (d2 j2) br2 j2).length := by
    simp [blockASlots]
  obtain ⟨hJ, h0⟩ := List.append_inj h hlen
  obtain ⟨hot, rfl, hMj⟩ := blockASlots_inj hj1 hj2 hJ
  obtain ⟨_, _, hM0⟩ := blockASlots_inj (by unfold majWidth; omega) (by unfold majWidth; omega) h0
  exact ⟨hot, rfl, fun k hk => ⟨(hM0 k hk).1, (hMj k hk).1, (hM0 k hk).2, (hMj k hk).2⟩⟩

private theorem eOpenList_inj {c κ ot1 ot2 sl1 sl2 : ℕ} {s1 s2 d1 d2 : ℕ → Bool} {br1 br2 : Bool}
    (h : eOpenList c κ ot1 s1 d1 br1 sl1 = eOpenList c κ ot2 s2 d2 br2 sl2) :
    ot1 = ot2 ∧ sl1 = sl2 ∧ ∀ k < privRep κ, s1 k = s2 k ∧ (d1 k ^^ br1) = (d2 k ^^ br2) := by
  unfold eOpenList at h
  have hlen : (blockASlots c κ ot1 s1 d1 br1 0).length =
      (blockASlots c κ ot2 s2 d2 br2 0).length := by
    simp [blockASlots]
  obtain ⟨h0, hSl⟩ := List.append_inj h hlen
  obtain ⟨hot, _, hM0⟩ := blockASlots_inj (by unfold majWidth; omega) (by unfold majWidth; omega) h0
  simp only [List.cons.injEq, and_true] at hSl
  exact ⟨hot, hSl, hM0⟩

private theorem alignList_length (c κ ot : ℕ) (s d : ℕ → ℕ → Bool) (br : Bool) (j : ℕ) :
    (alignList c κ ot s d br j).length = 2 * privRep κ := by
  simp [alignList, blockASlots]; omega

private theorem eOpenList_length (c κ ot : ℕ) (s d : ℕ → Bool) (br : Bool) (sl : ℕ) :
    (eOpenList c κ ot s d br sl).length = privRep κ + 1 := by
  simp [eOpenList, blockASlots]

private theorem majWireSlot_in_recvWindow {c κ ot w : ℕ}
    (hw : w < majWidth κ + majCircuitMaxGates κ) :
    otBase c κ ot + 5 * numPairs κ ≤ majWireSlot c κ ot w ∧
      majWireSlot c κ ot w < otBase c κ ot + comOTStride κ := by
  unfold majWireSlot zSlot circWireSlot comOTStride
  split_ifs <;> omega

/-- A list belongs to the sender-bank scratch window of slot `ot`. -/
private def isSenderList (c κ ot : ℕ) (ids : List ℕ) : Prop :=
  ∃ x ∈ ids, otBase c κ ot ≤ x ∧ x < otBase c κ ot + 5 * numPairs κ

/-- A list belongs to the receiver-bank scratch window of slot `ot`. -/
private def isRecvList (c κ ot : ℕ) (ids : List ℕ) : Prop :=
  ∃ x ∈ ids, otBase c κ ot + 5 * numPairs κ ≤ x ∧ x < otBase c κ ot + comOTStride κ

private theorem isRecvList_delta (c κ ot j k : ℕ) (side : Bool) :
    isRecvList c κ ot [bSlot c κ ot j k side, uSlot c κ ot] :=
  ⟨uSlot c κ ot, by simp, by unfold uSlot; omega, by unfold uSlot comOTStride; omega⟩

private theorem isRecvList_dOpen (c κ ot sl : ℕ) : isRecvList c κ ot (dOpenList c κ ot sl) :=
  ⟨uSlot c κ ot, by simp [dOpenList], by unfold uSlot; omega, by unfold uSlot comOTStride; omega⟩

private theorem isRecvList_finalCheck (c κ ot sl sc : ℕ) (e0 e1 : Bool) :
    isRecvList c κ ot (finalCheckList c κ ot sl sc e0 e1) := by
  have hw : (majCircuit κ).outWire < majWidth κ + majCircuitMaxGates κ :=
    lt_of_lt_of_le (majCircuit_wf κ).2.2 (Nat.add_le_add_left (majCircuit_gates_le κ) _)
  obtain ⟨hlo, hhi⟩ := majWireSlot_in_recvWindow (c := c) (ot := ot) hw
  exact ⟨majWireSlot c κ ot (majCircuit κ).outWire, by simp [finalCheckList], hlo, hhi⟩

private theorem isRecvList_zCheck (c κ ot : ℕ) (surv : ℕ → Bool) (j : ℕ) (d0 d1 : Bool)
    (hj : j < majWidth κ) : isRecvList c κ ot (zCheckList c κ ot surv j d0 d1) :=
  ⟨zSlot c κ ot j, by simp [zCheckList], by unfold zSlot; omega,
    by unfold zSlot comOTStride; omega⟩

private theorem isRecvList_circXor (c κ ot dst : ℕ) (srcs : List ℕ)
    (hd : dst < majWidth κ + majCircuitMaxGates κ) :
    isRecvList c κ ot (circXorList c κ ot dst srcs) := by
  obtain ⟨hlo, hhi⟩ := majWireSlot_in_recvWindow (c := c) (ot := ot) hd
  exact ⟨majWireSlot c κ ot dst, by simp [circXorList], hlo, hhi⟩

private theorem isSenderList_cS (c κ ot j k : ℕ) (hj : j < majWidth κ) (hk : k < privRep κ) :
    isSenderList c κ ot [cSSlot c κ ot j k] :=
  ⟨cSSlot c κ ot j k, by simp, by unfold cSSlot; omega,
    by have := pairIdx_lt hj hk; unfold cSSlot; omega⟩

private theorem isSenderList_a0 (c κ ot j k : ℕ) (side : Bool) (hj : j < majWidth κ)
    (hk : k < privRep κ) : isSenderList c κ ot [a0Slot c κ ot j k side] :=
  ⟨a0Slot c κ ot j k side, by simp, by unfold a0Slot; omega,
    by have := rotIdx_lt hj hk side; unfold a0Slot numRots at *; omega⟩

private theorem isSenderList_a1 (c κ ot j k : ℕ) (side : Bool) (hj : j < majWidth κ)
    (hk : k < privRep κ) : isSenderList c κ ot [a1Slot c κ ot j k side] :=
  ⟨a1Slot c κ ot j k side, by simp, by unfold a1Slot; omega,
    by have := rotIdx_lt hj hk side; unfold a1Slot numRots at *; omega⟩

private theorem isSenderList_align (c κ ot : ℕ) (surv delta : ℕ → ℕ → Bool) (br : Bool) (j : ℕ)
    (hj : j < majWidth κ) : isSenderList c κ ot (alignList c κ ot surv delta br j) :=
  ⟨aSlot c κ ot j 0 (surv j 0) (delta j 0 ^^ br), by
    simp only [alignList, List.mem_append, blockASlots, List.mem_map, List.mem_range]
    exact Or.inl ⟨0, privRep_pos κ, rfl⟩,
    by unfold aSlot a0Slot a1Slot; split_ifs <;> omega,
    by have := rotIdx_lt hj (privRep_pos κ) (surv j 0)
       unfold aSlot a0Slot a1Slot numRots at *; split_ifs <;> omega⟩

private theorem isSenderList_eOpen (c κ ot : ℕ) (surv0 delta0 : ℕ → Bool) (br : Bool) (sl : ℕ) :
    isSenderList c κ ot (eOpenList c κ ot surv0 delta0 br sl) :=
  ⟨aSlot c κ ot 0 0 (surv0 0) (delta0 0 ^^ br), by
    simp only [eOpenList, List.mem_append, blockASlots, List.mem_map, List.mem_range]
    exact Or.inl ⟨0, privRep_pos κ, rfl⟩,
    by unfold aSlot a0Slot a1Slot; split_ifs <;> omega,
    by have := rotIdx_lt (j := 0) (by unfold majWidth; omega) (privRep_pos κ) (surv0 0)
       unfold aSlot a0Slot a1Slot numRots at *; split_ifs <;> omega⟩

private theorem isSenderList_ne_of_range {c κ ot1 ot2 : ℕ} {L1 L2 : List ℕ}
    (hL1 : ∀ x ∈ L1, x < c ∨ (otBase c κ ot1 ≤ x ∧ x < otBase c κ ot1 + 5 * numPairs κ))
    (hL2 : isSenderList c κ ot2 L2) (hne : ot1 ≠ ot2) : L2 ≠ L1 := by
  intro hEq; subst hEq; obtain ⟨x, hx, hlo, hhi⟩ := hL2
  rcases hL1 x hx with hlt | ⟨hlo1, hhi1⟩
  · unfold otBase at hlo; omega
  · have hx1 : otBase c κ ot1 + (x - otBase c κ ot1) = x := by omega
    have hx2 : otBase c κ ot2 + (x - otBase c κ ot2) = x := by omega
    have ho := otBase_add_inj (c := c) (κ := κ) (o1 := x - otBase c κ ot1)
      (o2 := x - otBase c κ ot2) (by unfold comOTStride; omega) (by unfold comOTStride; omega)
      (hx1.trans hx2.symm)
    exact hne ho.1

private theorem isRecvList_ne_of_senderRange {c κ ot1 ot2 : ℕ} {L1 L2 : List ℕ}
    (hL1 : ∀ x ∈ L1, x < c ∨ (otBase c κ ot1 ≤ x ∧ x < otBase c κ ot1 + 5 * numPairs κ))
    (hL2 : isRecvList c κ ot2 L2) : L2 ≠ L1 := by
  intro hEq; subst hEq; obtain ⟨x, hx, hlo, hhi⟩ := hL2
  rcases hL1 x hx with hlt | ⟨hlo1, hhi1⟩
  · unfold otBase at hlo; omega
  · have hx1 : otBase c κ ot1 + (x - otBase c κ ot1) = x := by omega
    have hx2 : otBase c κ ot2 + (x - otBase c κ ot2) = x := by omega
    have ho := otBase_add_inj (c := c) (κ := κ) (o1 := x - otBase c κ ot1)
      (o2 := x - otBase c κ ot2) (by unfold comOTStride; omega) (by omega) (hx1.trans hx2.symm)
    omega

private theorem isRecvList_ne_of_range {c κ ot1 ot2 : ℕ} {L1 L2 : List ℕ}
    (hL1 : ∀ x ∈ L1, x < c ∨ (otBase c κ ot1 + 5 * numPairs κ ≤ x ∧
      x < otBase c κ ot1 + comOTStride κ))
    (hL2 : isRecvList c κ ot2 L2) (hne : ot1 ≠ ot2) : L2 ≠ L1 := by
  intro hEq; subst hEq; obtain ⟨x, hx, hlo, hhi⟩ := hL2
  rcases hL1 x hx with hlt | ⟨hlo1, hhi1⟩
  · unfold otBase at hlo; omega
  · have hx1 : otBase c κ ot1 + (x - otBase c κ ot1) = x := by omega
    have hx2 : otBase c κ ot2 + (x - otBase c κ ot2) = x := by omega
    have ho := otBase_add_inj (c := c) (κ := κ) (o1 := x - otBase c κ ot1)
      (o2 := x - otBase c κ ot2) (by omega) (by omega) (hx1.trans hx2.symm)
    exact hne ho.1

private theorem isSenderList_ne_of_recvRange {c κ ot1 ot2 : ℕ} {L1 L2 : List ℕ}
    (hL1 : ∀ x ∈ L1, x < c ∨ (otBase c κ ot1 + 5 * numPairs κ ≤ x ∧
      x < otBase c κ ot1 + comOTStride κ))
    (hL2 : isSenderList c κ ot2 L2) : L2 ≠ L1 := by
  intro hEq; subst hEq; obtain ⟨x, hx, hlo, hhi⟩ := hL2
  rcases hL1 x hx with hlt | ⟨hlo1, hhi1⟩
  · unfold otBase at hlo; omega
  · have hx1 : otBase c κ ot1 + (x - otBase c κ ot1) = x := by omega
    have hx2 : otBase c κ ot2 + (x - otBase c κ ot2) = x := by omega
    have ho := otBase_add_inj (c := c) (κ := κ) (o1 := x - otBase c κ ot1)
      (o2 := x - otBase c κ ot2) (by omega) (by unfold comOTStride; omega) (hx1.trans hx2.symm)
    omega

/-! ### Reusable `BankRel` scratch-commit / scratch-open and slot `of_other_open` frames -/

private theorem BankRel.of_commit_scratch {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim sim' : ComOTSimState} {ideal : ComOTState}
    (hb : BankRel C c oc κ p sim ideal) (hp : p ∉ C)
    (hBankEq : ∃ bits', sim'.simHCom.hcom.bank p = { sim.simHCom.hcom.bank p with bits := bits' } ∧
      (∀ x < c, bits' x = (sim.simHCom.hcom.bank p).bits x) ∧
      (∀ x, ((sim.simHCom.hcom.bank p).bits x).isSome = true →
        bits' x = (sim.simHCom.hcom.bank p).bits x) ∧
      (∀ x, (bits' x).isSome = true → x < c + oc * comOTStride κ))
    (hAnd : sim'.simHCom.andSlots p = sim.simHCom.andSlots p)
    (hScratch : ∀ x, c ≤ x → x < c + oc * comOTStride κ →
      ∀ exp, scratchOcc κ (sim'.simSender p (slotOTId c κ x))
          (sim'.simRecv (1 - p) (slotOTId c κ x)) (slotOff c κ x) = some exp →
        ((sim'.simHCom.hcom.bank p).bits x).isSome = exp) :
    BankRel C c oc κ p sim' ideal := by
  obtain ⟨bits', hBEq, hUser, hExt, hLt⟩ := hBankEq
  refine
    { simCap := by simpa only [hBEq] using hb.simCap
      idealCap := hb.idealCap, abortedEq := by simpa only [hBEq] using hb.abortedEq
      comDelUser := fun x hx => by simpa only [hBEq] using hb.comDelUser x hx
      openDelUser := fun l hl => by simpa only [hBEq] using hb.openDelUser l hl
      simBitsLt := fun x hx => by
        rw [hBEq] at hx
        exact hLt x hx
      idealBitsLt := hb.idealBitsLt
      comDelBits := fun x hx => by
        rw [hBEq] at hx ⊢
        dsimp only at hx ⊢
        have hOld := hb.comDelBits x hx
        rw [hExt x hOld]
        exact hOld
      openDelOpened := fun l hl => by
        rw [hBEq] at hl ⊢
        exact hb.openDelOpened l hl
      idealComDelBits := hb.idealComDelBits, idealOpenDelOpened := hb.idealOpenDelOpened
      idealOpenedXor := hb.idealOpenedXor
      corruptBits := fun hC => absurd hC hp, corruptOpened := fun hC => absurd hC hp
      corruptOpenedXor := fun hC => absurd hC hp, corruptAndHolds := fun hC => absurd hC hp
      corruptAndUser := fun hC => absurd hC hp
      honestBitsSub := fun _ x hx h => by
        rw [hBEq] at h
        dsimp only at h
        rw [hUser x hx] at h
        exact hb.honestBitsSub hp x hx h
      honestOpenedSub := fun _ => by simpa only [hBEq] using hb.honestOpenedSub hp
      honestAndUser := fun _ d hd => by simpa only [hAnd] using hb.honestAndUser hp d hd
      honestScratchBits := fun _ => hScratch }

private theorem BankRel.of_open_scratch {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim sim' : ComOTSimState} {ideal : ComOTState}
    (hb : BankRel C c oc κ p sim ideal) (hp : p ∉ C)
    (hBankEq : ∃ op', sim'.simHCom.hcom.bank p = { sim.simHCom.hcom.bank p with opened := op' } ∧
      (∀ l, l.all (· < c) = true → op' l = (sim.simHCom.hcom.bank p).opened l) ∧
      (∀ l, ((sim.simHCom.hcom.bank p).opened l).isSome = true → (op' l).isSome = true))
    (hAnd : sim'.simHCom.andSlots p = sim.simHCom.andSlots p)
    (hOcc : ∀ ot off, scratchOcc κ (sim'.simSender p ot) (sim'.simRecv (1 - p) ot) off =
      scratchOcc κ (sim.simSender p ot) (sim.simRecv (1 - p) ot) off) :
    BankRel C c oc κ p sim' ideal := by
  obtain ⟨op', hBEq, hUser, hExt⟩ := hBankEq
  refine
    { simCap := by simpa only [hBEq] using hb.simCap
      idealCap := hb.idealCap, abortedEq := by simpa only [hBEq] using hb.abortedEq
      comDelUser := fun x hx => by simpa only [hBEq] using hb.comDelUser x hx
      openDelUser := fun l hl => by simpa only [hBEq] using hb.openDelUser l hl
      simBitsLt := fun x hx => by
        rw [hBEq] at hx
        exact hb.simBitsLt x hx
      idealBitsLt := hb.idealBitsLt
      comDelBits := fun x hx => by
        rw [hBEq] at hx ⊢
        exact hb.comDelBits x hx
      openDelOpened := fun l hl => by
        rw [hBEq] at hl ⊢
        exact hExt l (hb.openDelOpened l hl)
      idealComDelBits := hb.idealComDelBits, idealOpenDelOpened := hb.idealOpenDelOpened
      idealOpenedXor := hb.idealOpenedXor
      corruptBits := fun hC => absurd hC hp, corruptOpened := fun hC => absurd hC hp
      corruptOpenedXor := fun hC => absurd hC hp, corruptAndHolds := fun hC => absurd hC hp
      corruptAndUser := fun hC => absurd hC hp
      honestBitsSub := fun _ => by simpa only [hBEq] using hb.honestBitsSub hp
      honestOpenedSub := fun _ l v hl hv => by
        rw [hBEq] at hv
        dsimp only at hv
        rw [hUser l hl] at hv
        exact hb.honestOpenedSub hp l v hl hv
      honestAndUser := fun _ d hd => by simpa only [hAnd] using hb.honestAndUser hp d hd
      honestScratchBits := fun _ x hge hlt exp hexp => by
        rw [hBEq]
        rw [hOcc] at hexp
        exact hb.honestScratchBits hp x hge hlt exp hexp }

/-- An unoccupied honest scratch slot (`scratchOcc = some false`) has `bits = none`. -/
private theorem BankRel.scratch_bit_none {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim : ComOTSimState} {ideal : ComOTState} (hb : BankRel C c oc κ p sim ideal) (hp : p ∉ C)
    {otId off : ℕ} (hot : otId < oc) (hoff : off < comOTStride κ)
    (hOcc : scratchOcc κ (sim.simSender p otId) (sim.simRecv (1 - p) otId) off = some false) :
    (sim.simHCom.hcom.bank p).bits (otBase c κ otId + off) = none := by
  have hlt : otBase c κ otId + off < c + oc * comOTStride κ := by
    unfold otBase
    have hmul : otId * comOTStride κ + comOTStride κ ≤ oc * comOTStride κ := by
      have := Nat.mul_le_mul_right (comOTStride κ) (Nat.succ_le_of_lt hot)
      simpa [Nat.succ_mul] using this
    omega
  have hsc := hb.honestScratchBits hp (otBase c κ otId + off) (by unfold otBase; omega) hlt false
    (by rwa [slotOTId_eq_of_offset hoff, slotOff_eq_of_offset hoff])
  exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hsc)

/-- Shared `BankRel` step for committing honest scratch slot(s) inside OT session `otId`. -/
private theorem BankRel.of_commit_slot_step {C : Finset (Fin 2)} {c oc κ : ℕ} {p : Fin 2}
    {sim sim' : ComOTSimState} {ideal : ComOTState} (hb : BankRel C c oc κ p sim ideal)
    (hp : p ∉ C) {otId : ℕ} {bits' : ℕ → Option Bool}
    (hBEq : sim'.simHCom.hcom.bank p = { sim.simHCom.hcom.bank p with bits := bits' })
    (hAnd : sim'.simHCom.andSlots p = sim.simHCom.andSlots p)
    (hUser : ∀ x < c, bits' x = (sim.simHCom.hcom.bank p).bits x)
    (hExt : ∀ x, ((sim.simHCom.hcom.bank p).bits x).isSome = true →
      bits' x = (sim.simHCom.hcom.bank p).bits x)
    (hLt : ∀ x, (bits' x).isSome = true → x < c + oc * comOTStride κ)
    (hOther : ∀ x, c ≤ x → x < c + oc * comOTStride κ → slotOTId c κ x ≠ otId →
      bits' x = (sim.simHCom.hcom.bank p).bits x ∧
      scratchOcc κ (sim'.simSender p (slotOTId c κ x)) (sim'.simRecv (1 - p) (slotOTId c κ x))
        (slotOff c κ x) =
      scratchOcc κ (sim.simSender p (slotOTId c κ x)) (sim.simRecv (1 - p) (slotOTId c κ x))
        (slotOff c κ x))
    (hSelf : ∀ x, c ≤ x → x < c + oc * comOTStride κ → slotOTId c κ x = otId →
      otBase c κ otId + slotOff c κ x = x →
      ∀ exp, scratchOcc κ (sim'.simSender p otId) (sim'.simRecv (1 - p) otId) (slotOff c κ x) =
        some exp →
      (bits' x).isSome = exp ∨
      (bits' x = (sim.simHCom.hcom.bank p).bits x ∧
        scratchOcc κ (sim.simSender p otId) (sim.simRecv (1 - p) otId) (slotOff c κ x) =
          some exp)) :
    BankRel C c oc κ p sim' ideal := by
  refine hb.of_commit_scratch hp ⟨bits', hBEq, hUser, hExt, hLt⟩ hAnd fun x hge hlt exp hexp => ?_
  rw [hBEq]; dsimp only
  by_cases hotEq : slotOTId c κ x = otId
  · have hDecomp : otBase c κ otId + slotOff c κ x = x := by
      rw [← hotEq]; unfold otBase slotOTId slotOff
      have := Nat.div_add_mod (x - c) (comOTStride κ); rw [Nat.mul_comm] at this; omega
    rw [hotEq] at hexp
    rcases hSelf x hge hlt hotEq hDecomp exp hexp with hDone | ⟨hB, hOld⟩
    · exact hDone
    · rw [hB]; rw [← hotEq] at hOld; exact hb.honestScratchBits hp x hge hlt exp hOld
  · obtain ⟨hB, hOcc⟩ := hOther x hge hlt hotEq
    rw [hB]; rw [hOcc] at hexp; exact hb.honestScratchBits hp x hge hlt exp hexp

/-- Shared `FotRel` frame when initializing one in-range `simFOT` entry (`rotSend`/`rotChoose`)
with `delivered = false`. -/
private theorem FotRel.of_rot_step {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim sim' : ComOTSimState} {track : MidTrack} (hf : FotRel C c oc κ sim track)
    {dir : Fin 2} {sid : ComOTSid}
    (hInRange : sid.otId < oc ∧ sid.block < majWidth κ ∧ sid.idx < privRep κ)
    (hABEq : sim'.simABits = sim.simABits)
    (hFOTNe : ∀ d' sid', d' ≠ dir ∨ sid' ≠ sid → sim'.simFOT d' sid' = sim.simFOT d' sid')
    (hSelfDelF : ((sim'.simFOT dir sid).getD {}).delivered = false)
    (hHonS : ∀ d', d' ∉ C → ∀ sid', sid'.otId < oc → sid'.block < majWidth κ →
      sid'.idx < privRep κ → sim'.simSender d' sid'.otId ≠ .aborted →
      ((sim'.simFOT d' sid').getD {}).senderMsgs.isSome =
        decide (rotIdx κ sid'.block sid'.idx sid'.side <
          senderRotLim κ (sim'.simSender d' sid'.otId)))
    (hHonR : ∀ d', (1 - d') ∉ C → ∀ sid', sid'.otId < oc → sid'.block < majWidth κ →
      sid'.idx < privRep κ → sim'.simRecv d' sid'.otId ≠ .aborted →
      ((sim'.simFOT d' sid').getD {}).receiverChoice.isSome =
        decide (rotIdx κ sid'.block sid'.idx sid'.side < recvBLim κ (sim'.simRecv d' sid'.otId)) ∧
      (rotIdx κ sid'.block sid'.idx sid'.side < recvBLim κ (sim'.simRecv d' sid'.otId) →
        (sim'.simFOT d' sid').isSome = true))
    (hAB : ∀ d', d' ∉ C → ∀ ot' < oc, ∀ j' < majWidth κ, ∀ k' < privRep κ, ∀ side' β,
      (sim'.simABits d' ot' (rotIdx κ j' k' side') β).isSome = true →
      ((1 - d') ∈ C ∧
        ((sim'.simFOT d' ⟨ot', j', k', side'⟩).getD {}).senderMsgs.isSome = true ∧
        ((sim'.simFOT d' ⟨ot', j', k', side'⟩).getD {}).receiverChoice = some β) ∨
      (pairIdx κ j' k' < (track d' ot').sOpenedCoin ∧
        (side' = ((track d' ot').sCS (pairIdx κ j' k') ^^ (track d' ot').sCR (pairIdx κ j' k')) ∨
          ((1 - d') ∈ C ∧
            side' = !((track d' ot').sCS (pairIdx κ j' k') ^^
              (track d' ot').sCR (pairIdx κ j' k')) ∧
            β = ((sim'.simHCom.hcom.bank (1 - d')).bits
              (bSlot c κ ot' j' k' side')).getD false)))) :
    FotRel C c oc κ sim' track :=
  { delNotAborted := fun d' sid' hDel => by
      by_cases hEq : d' = dir ∧ sid' = sid
      · rcases hEq with ⟨rfl, rfl⟩
        simp [hSelfDelF] at hDel
      · rw [hFOTNe _ _ (not_and_or.mp hEq)] at hDel ⊢
        exact hf.delNotAborted d' sid' hDel
    delHasBoth := fun d' sid' hDel => by
      by_cases hEq : d' = dir ∧ sid' = sid
      · rcases hEq with ⟨rfl, rfl⟩
        simp [hSelfDelF] at hDel
      · rw [hFOTNe _ _ (not_and_or.mp hEq)] at hDel ⊢
        exact hf.delHasBoth d' sid' hDel
    honestSenderInRange := hHonS
    honestSenderOutOfRange := fun d' hd' sid' hOut => by
      rw [hFOTNe _ _ (Or.inr fun heq => hOut (by subst heq; exact hInRange))]
      exact hf.honestSenderOutOfRange d' hd' sid' hOut
    honestRecvInRange := hHonR
    honestRecvOutOfRange := fun d' hd' sid' hOut => by
      rw [hFOTNe _ _ (Or.inr fun heq => hOut (by subst heq; exact hInRange))]
      exact hf.honestRecvOutOfRange d' hd' sid' hOut
    corruptRecvDeliveredABit := fun d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC => by
      by_cases hEq : d' = dir ∧ sid' = sid
      · rcases hEq with ⟨rfl, rfl⟩
        simp [hSelfDelF] at hDel
      · rw [hFOTNe _ _ (not_and_or.mp hEq)] at hDel hSM hRC
        rw [hABEq]
        exact hf.corruptRecvDeliveredABit d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC
    simABitsKnown := hAB }

private theorem SenderSlotInv.of_other_open {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2}
    {ot : ℕ} {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState} {track₁ track₂ : MidTrack}
    (hS : SenderSlotInv C c oc κ s ot sim₁ ideal₁ track₁)
    (hPh : sim₂.simSender s ot = sim₁.simSender s ot)
    (hAnn : sim₂.simSenderAnn s ot = sim₁.simSenderAnn s ot)
    (hCR : sim₂.simSentCoinR s ot = sim₁.simSentCoinR s ot)
    (hAB : sim₂.simABits s ot = sim₁.simABits s ot)
    (hFOT : ∀ j k side, sim₂.simFOT s ⟨ot, j, k, side⟩ = sim₁.simFOT s ⟨ot, j, k, side⟩)
    (hIdOT : ideal₂.otSlots s ot = ideal₁.otSlots s ot) (hTr : track₂ s ot = track₁ s ot)
    (hIdSB : ∀ id, ((ideal₁.hcomAnd.hcom.bank s).bits id).isSome = true →
      (ideal₂.hcomAnd.hcom.bank s).bits id = (ideal₁.hcomAnd.hcom.bank s).bits id)
    (hIdRB : ∀ id, ((ideal₁.hcomAnd.hcom.bank (1 - s)).bits id).isSome = true →
      (ideal₂.hcomAnd.hcom.bank (1 - s)).bits id = (ideal₁.hcomAnd.hcom.bank (1 - s)).bits id)
    (hRB_bits : ∀ id, ((sim₁.simHCom.hcom.bank (1 - s)).bits id).isSome = true →
      (sim₂.simHCom.hcom.bank (1 - s)).bits id = (sim₁.simHCom.hcom.bank (1 - s)).bits id)
    (hRB_open : ∀ ids, isRecvList c κ ot ids →
      (sim₂.simHCom.hcom.bank (1 - s)).opened ids = (sim₁.simHCom.hcom.bank (1 - s)).opened ids)
    (hSB_open : ∀ ids, isSenderList c κ ot ids →
      (sim₂.simHCom.hcom.bank s).opened ids = (sim₁.simHCom.hcom.bank s).opened ids)
    (hRA_ver : (1 - s) ∈ C → ∀ idD idA idB,
      sim₁.simHCom.andSlots (1 - s) idD = .verified idA idB →
      sim₂.simHCom.andSlots (1 - s) idD = .verified idA idB)
    (hUSome : (1 - s) ∈ C → (1 < (track₁ s ot).sOpenedAlign ∨ (track₁ s ot).sOpenedE = true) →
      ((sim₁.simHCom.hcom.bank (1 - s)).bits (uSlot c κ ot)).isSome = true) :
    SenderSlotInv C c oc κ s ot sim₂ ideal₂ track₂ :=
  { annMatch := fun sub h => by
      rw [hAnn] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS.annMatch sub h
      exact ⟨hIdOT ▸ h1, h2, h3, h4, by simpa only [hIdSB _ h5] using h5,
        by simpa only [hIdSB _ h6] using h6⟩
    idealSubValid := fun sub h => by
      rw [hIdOT] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := hS.idealSubValid sub h
      exact ⟨h1, h2, h3, by simpa only [hIdSB _ h4] using h4,
        by simpa only [hIdSB _ h5] using h5⟩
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
        simpa only [hRB_open _ (isRecvList_delta ..)] using h3b⟩, h4, h5, h6, h7, h8⟩
    waitFinalMatch := fun d sl e0 e1 hph => by
      rw [hPh] at hph
      rw [hTr, hIdOT]
      obtain ⟨he0, he1, hdOp, hCor, hHon⟩ := hS.waitFinalMatch d sl e0 e1 hph
      refine ⟨he0, he1, by simpa only [hRB_open _ (isRecvList_dOpen ..)] using hdOp, fun hC => ?_,
        fun hNC => ?_⟩
      · obtain ⟨hrSub, hrDel, z, hzOut, hcSome, hec⟩ := hCor hC
        have hBA := simBlockABranch_of_bits_ext hS hC hAB hRB_bits d 0
          (by unfold majWidth; omega) (Or.inl ⟨by simp [hph, SimSenderPhase.stage], by simp [hph]⟩)
        exact ⟨hrSub, hrDel, z, hzOut, by simpa only [hRB_bits _ hcSome] using hcSome,
          by simpa only [hRB_bits _ hcSome, hBA] using hec⟩
      · obtain ⟨hrSub, hFin'⟩ := hHon hNC
        refine ⟨hrSub, fun hOp => ?_⟩
        rw [hRB_open _ (isRecvList_finalCheck ..)] at hOp
        obtain ⟨hrDel, z, hzOut, hzBits⟩ := hFin' hOp
        exact ⟨hrDel, z, hzOut, (hIdRB _ (by simp [hzBits])).trans hzBits⟩
    noEscapeRecv := fun hC => by simpa only [hTr] using hS.noEscapeRecv hC
    afterWaitRecvRot := fun hC j hj k hk side hSt => by
      rw [hPh, hTr] at hSt
      obtain ⟨hb, hy⟩ := hS.afterWaitRecvRot hC j hj k hk side hSt
      exact ⟨by simpa only [hRB_bits _ hb] using hb, by simpa only [hRB_bits _ hy] using hy⟩
    rFailedAnyWitness := fun hC hFail => by
      rw [hTr] at hFail ⊢
      obtain ⟨pIdx, hpIdx, hNe⟩ := hS.rFailedAnyWitness hC hFail
      have hdec := decodePair_lt (lt_of_lt_of_le hpIdx (sOpenedCoin_le hS))
      have hby := hS.afterWaitRecvRot hC _ hdec.1 _ hdec.2
        ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx) (Or.inr (by omega))
      refine ⟨pIdx, hpIdx, ?_⟩
      dsimp only [decodePair] at hby hNe ⊢
      simpa only [hAB, hRB_bits _ hby.1, hRB_bits _ hby.2] using hNe
    corruptRecvDeltaOpened := fun hC hPast pIdx hpIdx => by
      rw [hTr] at hPast ⊢
      dsimp only [decodePair]
      rw [hRB_open _ (isRecvList_delta ..)]
      exact hS.corruptRecvDeltaOpened hC hPast pIdx hpIdx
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
      have hdec := decodePair_lt hpIdx
      have hCond : (match sim₁.simSender s ot with
          | .waitRecvRot _ idx => rotIdx κ (decodePair κ pIdx).1 (decodePair κ pIdx).2
              ((track₁ s ot).sCS pIdx ^^ (track₁ s ot).sCR pIdx) < idx
          | ph => 3 ≤ ph.stage ∧ ph ≠ .aborted) ∨ 0 < (track₁ s ot).sOpenedCoin := by
        left
        revert hSt
        cases sim₁.simSender s ot <;> simp [SimSenderPhase.stage]
      have hby := hS.afterWaitRecvRot hC _ hdec.1 _ hdec.2 _ hCond
      dsimp only [decodePair] at hby ⊢
      simpa only [hAB, hRB_bits _ hby.1, hRB_bits _ hby.2] using
        hS.corruptRecvAudPassed hC pIdx hpIdx hSt
    corruptRecvNoFailAfterAudit := fun hC hSt hAb => by
      rw [hPh] at hSt hAb
      rw [hTr]
      exact hS.corruptRecvNoFailAfterAudit hC hSt hAb
    corruptRecvVerZ := fun hC d hd j hj => by
      rw [hPh] at hd hj
      have hBd := hS.idxBounds
      have hjLt : j < majWidth κ := by
        cases h0 : sim₁.simSender s ot <;> simp only [h0, senderVerZLim] at hBd hj ⊢ <;> omega
      obtain ⟨hz, ho⟩ := hS.corruptRecvVerZ hC d hd j hj
      exact ⟨by simpa only [hRB_bits _ hz] using hz,
        by simpa only [hRB_open _ (isRecvList_zCheck _ _ _ _ j _ _ hjLt)] using ho⟩
    corruptRecvAlignMatch := fun hC d hd j hj1 hj2 => by
      rw [hPh] at hd
      rw [hTr] at hj2
      have huSome := hUSome hC (Or.inl (by omega))
      have hjLt : j < majWidth κ := lt_of_lt_of_le hj2 (sOpenedAlign_le hS)
      have hSt : 3 ≤ (sim₁.simSender s ot).stage ∧ sim₁.simSender s ot ≠ .aborted := by
        have hAl := hS.sOpenedAlignEq
        cases h0 : sim₁.simSender s ot <;>
          simp only [h0, SimSenderPhase.data?, SimSenderPhase.stage] at hAl hd ⊢ <;>
          first | exact (Option.some_ne_none _ hd.symm).elim | omega | exact ⟨by omega, by simp⟩
      have hBAj := simBlockABranch_of_bits_ext hS hC hAB hRB_bits d j hjLt (Or.inl hSt)
      have hBA0 := simBlockABranch_of_bits_ext hS hC hAB hRB_bits d 0
        (by unfold majWidth; omega) (Or.inl hSt)
      simpa only [hRB_bits _ huSome, hBAj, hBA0] using hS.corruptRecvAlignMatch hC d hd j hj1 hj2
    corruptRecvVerCirc := fun hC d hd g hg hgl => by
      rw [hPh] at hd hgl
      obtain ⟨hBit, hGate⟩ := hS.corruptRecvVerCirc hC d hd g hg hgl
      refine ⟨by simpa only [hRB_bits _ hBit] using hBit, ?_⟩
      cases hgt : (majCircuit κ).gates[g]'hg with
      | xor dst srcs const =>
        simp only [hgt] at hGate ⊢
        have hdst : dst < majWidth κ + majCircuitMaxGates κ := by
          have h1 := ((majCircuit_wf κ).2.1 g hg).1
          rw [hgt, MajGate.dst] at h1
          have h2 := majCircuit_gates_le κ
          omega
        rw [hRB_open _ (isRecvList_circXor _ _ _ dst srcs hdst)]
        exact hGate
      | and dst a b =>
        simp only [hgt] at hGate ⊢
        exact hRA_ver hC _ _ _ hGate
    corruptRecvNoEarlySub := fun hC hSt => by
      rw [hPh] at hSt
      rw [hIdOT]
      exact hS.corruptRecvNoEarlySub hC hSt
    honestAudOpened := fun hNC pIdx hpIdx => by
      rw [hTr] at hpIdx ⊢
      have hdec := decodePair_lt (lt_of_lt_of_le hpIdx (sOpenedCoin_le hS))
      obtain ⟨h1, ⟨a0, h2a, h2b⟩, ⟨a1, h3a, h3b⟩⟩ := hS.honestAudOpened hNC pIdx hpIdx
      dsimp only [decodePair] at h1 h2a h2b h3a h3b ⊢
      exact ⟨by simpa only [hSB_open _ (isSenderList_cS _ _ _ _ _ hdec.1 hdec.2)] using h1,
        ⟨a0, hAB ▸ h2a,
          by simpa only [hSB_open _ (isSenderList_a0 _ _ _ _ _ _ hdec.1 hdec.2)] using h2b⟩,
        ⟨a1, hAB ▸ h3a,
          by simpa only [hSB_open _ (isSenderList_a1 _ _ _ _ _ _ hdec.1 hdec.2)] using h3b⟩⟩
    honestCSOpenDom := fun pIdx hpIdx v hv => by
      rw [hTr]
      have hdec := decodePair_lt hpIdx
      rw [hSB_open _ (isSenderList_cS _ _ _ _ _ hdec.1 hdec.2)] at hv
      exact hS.honestCSOpenDom pIdx hpIdx v hv
    honestCRSync := fun hNC pIdx hpIdx hSt => by
      rw [hPh, hTr] at hSt
      rw [hCR, hTr]
      exact hS.honestCRSync hNC pIdx hpIdx hSt
    noEarlyEOpen := fun surv0 delta0 br sl hsl hSt => by
      rw [hPh] at hSt
      rw [hSB_open _ (isSenderList_eOpen ..)]
      exact hS.noEarlyEOpen surv0 delta0 br sl hsl hSt
    honestEOpened := fun d sl e0 e1 hph => by
      rw [hPh] at hph
      rw [hTr]
      obtain ⟨h1, h2⟩ := hS.honestEOpened d sl e0 e1 hph
      exact ⟨by simpa only [hSB_open _ (isSenderList_eOpen ..)] using h1,
        by simpa only [hSB_open _ (isSenderList_eOpen ..)] using h2⟩
    honestAlignOpenDom := fun hNC surv delta br j hj1 hj2 v hv => by
      rw [hTr]
      rw [hSB_open _ (isSenderList_align _ _ _ _ _ _ j hj2)] at hv
      exact hS.honestAlignOpenDom hNC surv delta br j hj1 hj2 v hv
    honestEOpenDom := fun hNC surv0 delta0 br sl hsl v hv => by
      rw [hTr, hIdOT]
      rw [hSB_open _ (isSenderList_eOpen ..)] at hv
      exact hS.honestEOpenDom hNC surv0 delta0 br sl hsl v hv }

private theorem RecvSlotInv.of_other_open {C : Finset (Fin 2)} {c oc κ : ℕ} {s : Fin 2}
    {ot : ℕ} {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState} {track₁ track₂ : MidTrack}
    (hR : RecvSlotInv C c oc κ s ot sim₁ ideal₁ track₁)
    (hPh : sim₂.simRecv s ot = sim₁.simRecv s ot)
    (hAnn : sim₂.simRecvAnn s ot = sim₁.simRecvAnn s ot)
    (hSPh : sim₂.simSender s ot = sim₁.simSender s ot)
    (hCR : sim₂.simSentCoinR s ot = sim₁.simSentCoinR s ot)
    (hFOT : ∀ j k side, ((sim₁.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs.isSome = true →
      ((sim₂.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs =
        ((sim₁.simFOT s ⟨ot, j, k, side⟩).getD {}).senderMsgs)
    (hIdOT : ideal₂.otSlots s ot = ideal₁.otSlots s ot) (hTr : track₂ s ot = track₁ s ot)
    (hIdRB : ∀ id, ((ideal₁.hcomAnd.hcom.bank (1 - s)).bits id).isSome = true →
      (ideal₂.hcomAnd.hcom.bank (1 - s)).bits id = (ideal₁.hcomAnd.hcom.bank (1 - s)).bits id)
    (hSB_bits : ∀ id, ((sim₁.simHCom.hcom.bank s).bits id).isSome = true →
      (sim₂.simHCom.hcom.bank s).bits id = (sim₁.simHCom.hcom.bank s).bits id)
    (hSB_open : ∀ ids, isSenderList c κ ot ids →
      (sim₂.simHCom.hcom.bank s).opened ids = (sim₁.simHCom.hcom.bank s).opened ids)
    (hRB_open : ∀ ids, isRecvList c κ ot ids →
      (sim₂.simHCom.hcom.bank (1 - s)).opened ids = (sim₁.simHCom.hcom.bank (1 - s)).opened ids)
    (hRB_scr : ∀ off, 5 * numPairs κ ≤ off → off < comOTStride κ →
      ((sim₂.simHCom.hcom.bank (1 - s)).bits (otBase c κ ot + off)).isSome = true →
      ((sim₁.simHCom.hcom.bank (1 - s)).bits (otBase c κ ot + off)).isSome = true) :
    RecvSlotInv C c oc κ s ot sim₂ ideal₂ track₂ := by
  refine
    { annMatch := fun sub h => by
        rw [hAnn] at h
        obtain ⟨h1, h2, h3, h4⟩ := hR.annMatch sub h
        exact ⟨hIdOT ▸ h1, h2, h3, by simpa only [hIdRB _ h4] using h4⟩
      idealSubValid := fun sub h => by
        rw [hIdOT] at h
        obtain ⟨h1, h2, h3⟩ := hR.idealSubValid sub h
        exact ⟨h1, h2, by simpa only [hIdRB _ h3] using h3⟩
      idleIff := by simpa only [hPh, hAnn] using hR.idleIff
      dataSub := fun d h => by
        rw [hPh] at h
        rw [hIdOT]
        exact hR.dataSub d h
      doneIff := fun s0 s1 sl => by simpa only [hPh, hIdOT] using hR.doneIff s0 s1 sl
      doneHasOut := fun s0 s1 sl h => by
        rw [hPh] at h
        rw [hIdOT]
        exact hR.doneHasOut s0 s1 sl h
      delHasSub := by simpa only [hIdOT] using hR.delHasSub
      abortedIff := by simpa only [hPh, hIdOT] using hR.abortedIff
      notBothDoneAborted := by simpa only [hIdOT] using hR.notBothDoneAborted
      idxBounds := by simpa only [hPh] using hR.idxBounds
      rCoinSentEq := by simpa only [hPh, hTr] using hR.rCoinSentEq
      rAuditedEq := fun hNC => by simpa only [hPh, hTr] using hR.rAuditedEq hNC
      rOpenedDeltaEq := by simpa only [hPh, hTr] using hR.rOpenedDeltaEq
      rOpenedDEq := by simpa only [hPh, hTr] using hR.rOpenedDEq
      rAlignZero := by simpa only [hTr] using hR.rAlignZero
      sentCoinRDom := fun p => by simpa only [hCR, hTr] using hR.sentCoinRDom p
      trackDataMatch := fun d hd => by
        rw [hPh] at hd ⊢
        rw [hTr]
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hR.trackDataMatch d hd
        exact ⟨fun p hp => hCR ▸ h1 p hp,
          fun hC p hp => by
            have hdec := decodePair_lt (lt_of_lt_of_le hp (rCoinSent_le hR))
            have hcs := hR.afterWaitCoinS hC _ hdec.1 _ hdec.2 (Or.inr (by omega))
            dsimp only [decodePair] at hcs ⊢
            simpa only [hSB_bits _ hcs] using h2 hC p hp,
          h3, h4, h5, h6,
          fun j hj1 hj2 => by
            have hBd := hR.idxBounds
            have hjLt : j < majWidth κ := by
              cases h0 : sim₁.simRecv s ot <;> simp only [h0] at hBd hj2 <;> omega
            obtain ⟨ha0, ha1⟩ := h7 j hj1 hj2
            exact ⟨by simpa only [hSB_open _ (isSenderList_align _ _ _ _ _ _ j hjLt)] using ha0,
              by simpa only [hSB_open _ (isSenderList_align _ _ _ _ _ _ j hjLt)] using ha1⟩,
          h8⟩
      noEscapeSend := fun hC => by simpa only [hTr] using hR.noEscapeSend hC
      afterRotRecv := fun j hj k hk side hSt => by
        rw [hPh, hTr] at hSt
        obtain ⟨ha0, ha1, hsm⟩ := hR.afterRotRecv j hj k hk side hSt
        exact ⟨by simpa only [hSB_bits _ ha0] using ha0,
          by simpa only [hSB_bits _ ha1] using ha1,
          by simpa only [hFOT j k side hsm] using hsm⟩
      recvScratchHasSender :=
        ⟨fun j hj k hk side hy => by
          have hoff : 5 * numPairs κ ≤ 5 * numPairs κ + 2 * rotIdx κ j k side + 1 ∧
              5 * numPairs κ + 2 * rotIdx κ j k side + 1 < comOTStride κ := by
            have := rotIdx_lt hj hk side
            unfold numRots at this
            unfold comOTStride
            omega
          have heq : ySlot c κ ot j k side =
              otBase c κ ot + (5 * numPairs κ + 2 * rotIdx κ j k side + 1) := by
            unfold ySlot
            omega
          have hy1 := hRB_scr _ hoff.1 hoff.2 (heq ▸ hy)
          have hsm := hR.recvScratchHasSender.1 j hj k hk side (heq.symm ▸ hy1)
          simpa only [hFOT j k side hsm] using hsm,
         fun ⟨off, hlo, hhi, hb⟩ j hj k hk side => by
          have hsm := hR.recvScratchHasSender.2 ⟨off, hlo, hhi, hRB_scr off (by omega) hhi hb⟩
            j hj k hk side
          simpa only [hFOT j k side hsm] using hsm⟩
      afterWaitCoinS := fun hC j hj k hk hSt => by
        rw [hPh, hTr] at hSt
        have hcs := hR.afterWaitCoinS hC j hj k hk hSt
        rw [hSB_bits _ hcs]
        exact hcs
      corruptSendCoinTrack := fun hC p hp => by
        rw [hTr] at hp ⊢
        exact (hR.of_bank_monotone_corrupt hFOT hSB_bits hC).1 p hp
      sFailedAnyWitness := fun hC hF => by
        rw [hTr] at hF ⊢
        exact (hR.of_bank_monotone_corrupt hFOT hSB_bits hC).2.1 hF
      corruptSendAudPassed := fun hC p hp hSt => by
        rw [hPh] at hSt
        rw [hTr]
        exact (hR.of_bank_monotone_corrupt hFOT hSB_bits hC).2.2 p hp hSt
      corruptSendNoFailAfterAudit := fun hC hSt hAb => by
        rw [hPh] at hSt hAb
        rw [hTr]
        exact hR.corruptSendNoFailAfterAudit hC hSt hAb
      corruptSenderNoEarlySub := fun hC hSt => by
        rw [hPh] at hSt
        rw [hIdOT]
        exact hR.corruptSenderNoEarlySub hC hSt
      honestPairSync := fun hNC d hd p hp => by
        rw [hPh] at hd hp
        rw [hSPh, hTr]
        exact hR.honestPairSync hNC d hd p hp
      rDeltaOpened := fun p hp => by
        rw [hTr] at hp ⊢
        dsimp only [decodePair]
        rw [hRB_open _ (isRecvList_delta ..)]
        exact hR.rDeltaOpened p hp
      rDBitOpened := fun hD d hd => by
        rw [hTr] at hD ⊢
        rw [hPh] at hd
        rw [hRB_open _ (isRecvList_dOpen ..)]
        exact hR.rDBitOpened hD d hd
      noEarlyFinalOpen := fun sOut sC e0 e1 hlt hSt => by
        rw [hPh, hTr] at hSt
        rw [hRB_open _ (isRecvList_finalCheck ..)]
        exact hR.noEarlyFinalOpen sOut sC e0 e1 hlt hSt
      rDeltaOpenDom := fun j hj k hk side v hv => by
        rw [hRB_open _ (isRecvList_delta ..)] at hv
        rw [hTr]
        exact hR.rDeltaOpenDom j hj k hk side v hv
      rDOpenDom := fun sc hsc v hv => by
        rw [hRB_open _ (isRecvList_dOpen ..)] at hv
        rw [hTr]
        exact hR.rDOpenDom sc hsc v hv }

/-! ### Extended `simSyncOT` preservation helper -/

private theorem runWith_simSyncOT_ext {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (sender : Fin 2) (otId : ℕ) :
    ∃ s1, ProbOracleComp.runWith (idealPureOracle C)
        (simSyncOT C (otCap κ) sender otId sim) ideal = PMF.pure (s1, ideal) ∧
      GoodInv C cap otCap κ s1 ideal track ∧
      s1.simHCom = sim.simHCom ∧ s1.simFOT = sim.simFOT ∧ s1.simABits = sim.simABits ∧
      s1.simSentCoinR = sim.simSentCoinR ∧
      (s1.simSender sender otId = sim.simSender sender otId ∨
        (sim.simSender sender otId = .idle ∧ ∃ d, s1.simSender sender otId = .rotSend d 0)) ∧
      (s1.simRecv sender otId = sim.simRecv sender otId ∨
        (sim.simRecv sender otId = .idle ∧ ∃ d, s1.simRecv sender otId = .rotChoose d 0)) := by
  obtain ⟨s1, hrun, hInv1⟩ := runWith_simSyncOT hInv sender otId
  refine ⟨s1, hrun, hInv1, ?_⟩
  unfold simSyncOT at hrun
  dsimp only at hrun
  by_cases h : (!decide (otId < otCap κ) ||
      !(decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone) &&
        !(decide (1 - sender ∉ C) && (sim.simRecvAnn sender otId).isNone)) = true
  · simp only [h, ↓reduceIte, ProbOracleComp.runWith_pure] at hrun
    have hEq : (sim, ideal) = (s1, ideal) := by
      rw [← PMF.mem_support_pure_iff, ← hrun, PMF.mem_support_pure_iff]
    cases hEq
    exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hrun
    rw [ProbOracleComp.runWith_bind] at hrun
    erw [ProbOracleComp.runWith_query] at hrun
    simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ComOTState.stepBackdoor,
      ComOTSlotState.status, ProbOracleComp.runWith_pure] at hrun
    let sMid : ComOTSimState :=
      if (decide (sender ∉ C) && (sim.simSenderAnn sender otId).isNone) = true then
        match (ideal.otSlots sender otId).senderSub with
        | some sub =>
          let s' : ComOTSimState :=
            { sim with
              simSenderAnn := Function.update sim.simSenderAnn sender
                (Function.update (sim.simSenderAnn sender) otId (some sub)) }
          let d : SimSenderData :=
            { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut }
          match s'.simSender sender otId with
          | .idle => s'.setSender sender otId (.rotSend d 0)
          | _ => s'
        | none => sim
      else sim
    let sFin : ComOTSimState :=
      if (decide (1 - sender ∉ C) && (sim.simRecvAnn sender otId).isNone) = true then
        match (ideal.otSlots sender otId).recvSub with
        | some sub =>
          let s' : ComOTSimState :=
            { sMid with
              simRecvAnn := Function.update sMid.simRecvAnn sender
                (Function.update (sMid.simRecvAnn sender) otId (some sub)) }
          let d : SimRecvData := { slotC := sub.slotC, slotOut := sub.slotOut }
          match s'.simRecv sender otId with
          | .idle => s'.setRecv sender otId (.rotChoose d 0)
          | _ => s'
        | none => sMid
      else sMid
    have hMid : sMid.simHCom = sim.simHCom ∧ sMid.simFOT = sim.simFOT ∧
        sMid.simABits = sim.simABits ∧ sMid.simSentCoinR = sim.simSentCoinR ∧
        sMid.simRecv = sim.simRecv ∧ sMid.simRecvAnn = sim.simRecvAnn ∧
        (sMid.simSender sender otId = sim.simSender sender otId ∨
          (sim.simSender sender otId = .idle ∧
            ∃ d, sMid.simSender sender otId = .rotSend d 0)) := by
      dsimp only [sMid]
      split_ifs
      · cases (ideal.otSlots sender otId).senderSub with
        | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
        | some sub =>
          cases hph : sim.simSender sender otId with
          | idle =>
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl,
              { slot0 := sub.slot0, slot1 := sub.slot1, slotOut := sub.slotOut }, ?_⟩⟩
            simp [ComOTSimState.setSender]
          | _ =>
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ?_⟩
            dsimp only
            exact hph
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
    have hEq : (sFin, ideal) = (s1, ideal) := by
      rw [← PMF.mem_support_pure_iff, ← hrun, PMF.mem_support_pure_iff]
      rfl
    have hs1 : s1 = sFin := (Prod.mk.inj hEq).1.symm
    subst hs1
    have hFin : sFin.simHCom = sMid.simHCom ∧ sFin.simFOT = sMid.simFOT ∧
        sFin.simABits = sMid.simABits ∧ sFin.simSentCoinR = sMid.simSentCoinR ∧
        sFin.simSender = sMid.simSender ∧
        (sFin.simRecv sender otId = sMid.simRecv sender otId ∨
          (sMid.simRecv sender otId = .idle ∧ ∃ d, sFin.simRecv sender otId = .rotChoose d 0)) := by
      dsimp only [sFin]
      split_ifs
      · cases (ideal.otSlots sender otId).recvSub with
        | none => exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
        | some sub =>
          cases hph : sMid.simRecv sender otId with
          | idle =>
            refine ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl,
              { slotC := sub.slotC, slotOut := sub.slotOut }, ?_⟩⟩
            simp [ComOTSimState.setRecv]
          | _ =>
            refine ⟨rfl, rfl, rfl, rfl, rfl, Or.inl ?_⟩
            dsimp only
            exact hph
      · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
    exact ⟨hFin.1.trans hMid.1, hFin.2.1.trans hMid.2.1, hFin.2.2.1.trans hMid.2.2.1,
      hFin.2.2.2.1.trans hMid.2.2.2.1, by rw [hFin.2.2.2.2.1]; exact hMid.2.2.2.2.2.2,
      by rw [hMid.2.2.2.2.1] at hFin; exact hFin.2.2.2.2.2⟩

/-! ### Shared honest-sender abort, pure-phase, early-step, and early-commit frames -/

private theorem goodInv_sender_abort {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) (hNotIdle : sim.simSender sender otId ≠ .idle)
    (hNotDone : ∀ sc sl, sim.simSender sender otId ≠ .done sc sl)
    (hNotAb : sim.simSender sender otId ≠ .aborted) :
    GoodInv C cap otCap κ (sim.setSender sender otId .aborted)
      (ideal.stepBackdoor (.abortOT sender otId sender)).2 track := by
  let sim' := sim.setSender sender otId .aborted
  let ideal' := (ideal.stepBackdoor (.abortOT sender otId sender)).2
  have hS0 := hInv.senderSlot sender hs otId hot
  have hDelF := hS0.notDelivered_of_ne_done hNotDone
  have hAnnSome := hS0.annSome_of_ne_idle hNotIdle
  have hOTSelf : ideal'.otSlots sender otId =
      { ideal.otSlots sender otId with senderAborted := true } := by
    simp [ideal', ComOTState.stepBackdoor, hDelF, ComOTState.setOT]
  have hOTNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → ideal'.otSlots s1 ot1 = ideal.otSlots s1 ot1 :=
    fun s1 ot1 hne => by
      simp only [ideal', ComOTState.stepBackdoor, hDelF, ↓reduceIte]
      exact setOT_ne ideal sender s1 otId ot1 _ hne
  have hHCom : ideal'.hcomAnd = ideal.hcomAnd := by
    simp [ideal', ComOTState.stepBackdoor, hDelF, ComOTState.setOT]
  refine
    { otCapEq := by simp [ComOTState.stepBackdoor, hDelF, ComOTState.setOT, hInv.otCapEq]
      bankRel := fun q => by
        by_cases hqs : q = sender
        · subst hqs
          have hb := hInv.bankRel q
          have hb1 := hb.congr rfl (by rw [hHCom]) rfl (by rw [hHCom]) rfl rfl
          exact { hb1 with
            honestScratchBits := fun hqC id hge hlt exp hexp => by
              by_cases hotEq : slotOTId (cap κ) κ id = otId
              · rw [hotEq] at hexp
                have hEqO : scratchOcc κ (sim.simSender q otId) (sim.simRecv (1 - q) otId)
                    (slotOff (cap κ) κ id) = some exp := by
                  simp only [ComOTSimState.setSender, Function.update_self] at hexp
                  unfold scratchOcc at hexp ⊢
                  by_cases h4 : slotOff (cap κ) κ id < 4 * numPairs κ
                  · simp [h4] at hexp
                  · by_cases h5 : slotOff (cap κ) κ id < 5 * numPairs κ
                    · simp [h4, h5] at hexp
                    · simpa [h4, h5] using hexp
                rw [← hotEq] at hEqO
                exact hb.honestScratchBits hqC id hge hlt exp hEqO
              · rw [setSender_ne sim q q otId _ .aborted (Or.inr hotEq)] at hexp
                exact hb.honestScratchBits hqC id hge hlt exp hexp }
        · exact (hInv.bankRel q).congr rfl (by rw [hHCom]) rfl (by rw [hHCom])
            (funext fun _ => setSender_ne sim sender q otId _ .aborted (Or.inl hqs)) rfl
      fotRel :=
        { hInv.fotRel with
          honestSenderInRange := fun dir hdir sid h1 h2 h3 hab => by
            by_cases hEq : dir = sender ∧ sid.otId = otId
            · rcases hEq with ⟨rfl, h2'⟩
              simp [ComOTSimState.setSender, h2'] at hab
            · rw [setSender_ne sim sender dir otId sid.otId .aborted (not_and_or.mp hEq)] at hab ⊢
              exact hInv.fotRel.honestSenderInRange dir hdir sid h1 h2 h3 hab }
      senderSlot := fun s1 hs1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact { hS0 with
            annMatch := fun sub h => by
              rw [hOTSelf, hHCom]
              exact hS0.annMatch sub h
            idealSubValid := fun sub h => by
              rw [hOTSelf] at h
              rw [hHCom]
              exact hS0.idealSubValid sub h
            idleIff := by simp [ComOTSimState.setSender, hAnnSome]
            dataSub := fun _ h => by simp [ComOTSimState.setSender, SimSenderPhase.data?] at h
            doneIff := fun _ _ => by simp [ComOTSimState.setSender, ideal', hOTSelf, hDelF]
            delHasSub := fun h => by
              rw [hOTSelf] at h
              simp [hDelF] at h
            abortedIff := by simp [ComOTSimState.setSender, ideal', hOTSelf]
            notBothDoneAborted := fun h => by
              rw [hOTSelf] at h
              simp [hDelF] at h
            idxBounds := by simp [ComOTSimState.setSender]
            sOpenedCoinEq := by simp [ComOTSimState.setSender, sOpenedCoin_le hS0]
            sOpenedAlignEq := by
              simp [ComOTSimState.setSender, one_le_sOpenedAlign hS0, sOpenedAlign_le hS0]
            sOpenedEEq := by simp [ComOTSimState.setSender]
            trackDataMatch := fun _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.data?] at h
            waitFinalMatch := fun _ _ _ _ h => by simp [ComOTSimState.setSender] at h
            afterWaitRecvRot := fun hC j hj k hk side h => by
              rcases h with h | h
              · simp [ComOTSimState.setSender] at h
              · exact hS0.afterWaitRecvRot hC j hj k hk side (Or.inr h)
            corruptRecvAudPassed := fun _ _ _ h => by simp [ComOTSimState.setSender] at h
            corruptRecvNoFailAfterAudit := fun _ _ h => by simp [ComOTSimState.setSender] at h
            corruptRecvVerZ := fun _ _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.data?] at h
            corruptRecvAlignMatch := fun _ _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.data?] at h
            corruptRecvVerCirc := fun _ _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.data?] at h
            corruptRecvNoEarlySub := fun _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.stage] at h
            honestCRSync := fun hNC pIdx hpIdx h => by
              simp only [ComOTSimState.setSender, Function.update_self] at h
              refine hS0.honestCRSync hNC pIdx hpIdx ?_
              have hCoin := hS0.sOpenedCoinEq
              cases hph : sim.simSender s1 ot1 <;>
                simp only [hph, SimSenderPhase.stage] at hCoin hNotAb ⊢ <;> omega
            noEarlyEOpen := fun _ _ _ _ _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.stage] at h
            honestEOpened := fun _ _ _ _ h => by simp [ComOTSimState.setSender] at h
            honestEOpenDom := fun hNC s0 d0 br sl hsl v hv => by
              rw [hOTSelf]
              exact hS0.honestEOpenDom hNC s0 d0 br sl hsl v hv }
        · exact (hInv.senderSlot s1 hs1 ot1 hot1).of_bank_monotone
            (setSender_ne sim sender s1 otId ot1 .aborted (not_and_or.mp hEq)) rfl rfl rfl
            (fun _ _ _ => rfl) (hOTNe _ _ (not_and_or.mp hEq)) rfl (fun _ _ => by rw [hHCom])
            (fun _ _ => by rw [hHCom]) (fun _ _ => rfl) (fun _ _ _ _ ho => ho)
            (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs1 hC hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          have hR0 := hInv.recvSlot s1 hr1 ot1 hot1
          exact { hR0 with
            annMatch := fun sub h => by
              rw [hOTSelf, hHCom]
              exact hR0.annMatch sub h
            idealSubValid := fun sub h => by
              rw [hOTSelf] at h
              rw [hHCom]
              exact hR0.idealSubValid sub h
            dataSub := fun d h => by
              rw [hOTSelf]
              exact hR0.dataSub d h
            doneIff := fun s0 s1' sl => by
              rw [hOTSelf]
              exact hR0.doneIff s0 s1' sl
            doneHasOut := fun s0 s1' sl h => by
              rw [hOTSelf]
              exact hR0.doneHasOut s0 s1' sl h
            delHasSub := by
              rw [hOTSelf]
              exact hR0.delHasSub
            abortedIff := by
              rw [hOTSelf]
              exact hR0.abortedIff
            notBothDoneAborted := by
              rw [hOTSelf]
              exact hR0.notBothDoneAborted
            corruptSenderNoEarlySub := fun hC => absurd hC hs
            honestPairSync := fun hNC dR hdR pIdx hpIdx =>
              ⟨(hR0.honestPairSync hNC dR hdR pIdx hpIdx).1,
               (hR0.honestPairSync hNC dR hdR pIdx hpIdx).2.1,
               fun _ h => by simp [ComOTSimState.setSender, SimSenderPhase.data?] at h⟩ }
        · exact (hInv.recvSlot s1 hr1 ot1 hot1).of_bank_monotone rfl rfl
            (setSender_ne sim sender s1 otId ot1 .aborted (not_and_or.mp hEq)) rfl
            (fun _ _ _ _ => rfl) (hOTNe _ _ (not_and_or.mp hEq)) rfl (fun _ _ => by rw [hHCom])
            (fun _ _ => rfl) (fun _ _ _ ho => ho) (fun _ _ => rfl) (fun _ _ hy => hy)
      corruptSenderIdle := fun s1 hC ot1 => by
        rw [setSender_ne sim sender s1 otId ot1 .aborted (Or.inl fun h => hs (h ▸ hC))]
        exact hInv.corruptSenderIdle s1 hC ot1
      corruptRecvIdle := hInv.corruptRecvIdle
      outOfRangeIdle := fun s1 ot1 hge => by
        have ho := hInv.outOfRangeIdle s1 ot1 hge
        rw [setSender_ne sim sender s1 otId ot1 .aborted (Or.inr (by omega)),
          hOTNe s1 ot1 (Or.inr (by omega))]
        exact ho }

private theorem goodInv_sender_purePhase {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) (nextPh : SimSenderPhase) (tr' : SlotTrack)
    (hOldNotAb : sim.simSender sender otId ≠ .aborted) (hNextNotAb : nextPh ≠ .aborted)
    (hRotLim : senderRotLim κ nextPh = senderRotLim κ (sim.simSender sender otId))
    (hCSLim : senderCSLim κ nextPh = senderCSLim κ (sim.simSender sender otId))
    (hCoinSame : tr'.sOpenedCoin = (track sender otId).sOpenedCoin)
    (hCSSame : ∀ pIdx < tr'.sOpenedCoin, tr'.sCS pIdx = (track sender otId).sCS pIdx ∧
      tr'.sCR pIdx = (track sender otId).sCR pIdx)
    (hSNew : SenderSlotInv C (cap κ) (otCap κ) κ sender otId (sim.setSender sender otId nextPh)
      ideal (track.set sender otId tr'))
    (hRNew : (1 - sender) ∉ C → RecvSlotInv C (cap κ) (otCap κ) κ sender otId
      (sim.setSender sender otId nextPh) ideal (track.set sender otId tr')) :
    GoodInv C cap otCap κ (sim.setSender sender otId nextPh) ideal (track.set sender otId tr') := by
  refine
    { otCapEq := hInv.otCapEq
      bankRel := fun q => by
        by_cases hqs : q = sender
        · subst hqs
          have hb := hInv.bankRel q
          exact { hb with
            honestScratchBits := fun hqC id hge hlt exp hexp => by
              by_cases hotEq : slotOTId (cap κ) κ id = otId
              · rw [hotEq] at hexp
                have hocc : scratchOcc κ nextPh (sim.simRecv (1 - q) otId) (slotOff (cap κ) κ id) =
                    scratchOcc κ (sim.simSender q otId) (sim.simRecv (1 - q) otId)
                      (slotOff (cap κ) κ id) := by
                  unfold scratchOcc
                  by_cases h4 : slotOff (cap κ) κ id < 4 * numPairs κ
                  · simp only [h4, ↓reduceIte]
                    cases h1 : nextPh <;> cases h2 : sim.simSender q otId <;>
                      first | exact absurd h1 hNextNotAb | exact absurd h2 hOldNotAb |
                        (simp only [h1, h2] at hRotLim; simp [hRotLim])
                  · by_cases h5 : slotOff (cap κ) κ id < 5 * numPairs κ
                    · simp only [h4, h5, ↓reduceIte]
                      cases h1 : nextPh <;> cases h2 : sim.simSender q otId <;>
                        first | exact absurd h1 hNextNotAb | exact absurd h2 hOldNotAb |
                          (simp only [h1, h2] at hCSLim; simp [hCSLim])
                    · simp only [h4, h5, ↓reduceIte]
                simp only [ComOTSimState.setSender, Function.update_self] at hexp
                rw [hocc, ← hotEq] at hexp
                exact hb.honestScratchBits hqC id hge hlt exp hexp
              · rw [setSender_ne sim q q otId _ nextPh (Or.inr hotEq)] at hexp
                exact hb.honestScratchBits hqC id hge hlt exp hexp }
        · exact (hInv.bankRel q).congr rfl rfl rfl rfl
            (funext fun _ => setSender_ne sim sender q otId _ nextPh (Or.inl hqs)) rfl
      fotRel :=
        { hInv.fotRel with
          honestSenderInRange := fun dir hdir sid h1 h2 h3 hab => by
            by_cases hEq : dir = sender ∧ sid.otId = otId
            · rcases hEq with ⟨rfl, h2'⟩
              simp only [ComOTSimState.setSender, h2', Function.update_self, hRotLim]
              have hOld := hInv.fotRel.honestSenderInRange dir hdir sid h1 h2 h3 (by rwa [h2'])
              rwa [h2'] at hOld
            · rw [setSender_ne sim sender dir otId sid.otId nextPh (not_and_or.mp hEq)] at hab ⊢
              exact hInv.fotRel.honestSenderInRange dir hdir sid h1 h2 h3 hab
          simABitsKnown := fun dir hdir ot' hot' j hj k hk side β hSome => by
            by_cases hEq : dir = sender ∧ ot' = otId
            · rcases hEq with ⟨rfl, rfl⟩
              rcases hInv.fotRel.simABitsKnown dir hdir ot' hot' j hj k hk side β hSome with
                h1 | ⟨h2, h3⟩
              · exact Or.inl h1
              · refine Or.inr ⟨?_, ?_⟩
                · simp only [MidTrack.set, Function.update_self, hCoinSame]
                  exact h2
                · have hc := hCSSame (pairIdx κ j k) (by omega)
                  dsimp only [MidTrack.set]
                  rw [Function.update_self, Function.update_self, hc.1, hc.2]
                  exact h3
            · rw [MidTrack.set_ne track sender dir otId ot' tr' (not_and_or.mp hEq)]
              exact hInv.fotRel.simABitsKnown dir hdir ot' hot' j hj k hk side β hSome }
      senderSlot := fun s1 hs1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact hSNew
        · exact (hInv.senderSlot s1 hs1 ot1 hot1).of_bank_monotone
            (setSender_ne sim sender s1 otId ot1 nextPh (not_and_or.mp hEq)) rfl rfl rfl
            (fun _ _ _ => rfl) rfl
            (MidTrack.set_ne track sender s1 otId ot1 tr' (not_and_or.mp hEq))
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ ho => ho)
            (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs1 hC hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact hRNew hr1
        · exact (hInv.recvSlot s1 hr1 ot1 hot1).of_bank_monotone rfl rfl
            (setSender_ne sim sender s1 otId ot1 nextPh (not_and_or.mp hEq)) rfl
            (fun _ _ _ _ => rfl) rfl
            (MidTrack.set_ne track sender s1 otId ot1 tr' (not_and_or.mp hEq))
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ ho => ho) (fun _ _ => rfl)
            (fun _ _ hy => hy)
      corruptSenderIdle := fun s1 hC ot1 => by
        rw [setSender_ne sim sender s1 otId ot1 nextPh (Or.inl fun h => hs (h ▸ hC))]
        exact hInv.corruptSenderIdle s1 hC ot1
      corruptRecvIdle := hInv.corruptRecvIdle
      outOfRangeIdle := fun s1 ot1 hge => by
        have ho := hInv.outOfRangeIdle s1 ot1 hge
        rw [setSender_ne sim sender s1 otId ot1 nextPh (Or.inr (by omega))]
        exact ho }

/-- Index-bound predicate for `SimSenderPhase` (non-dependent helper for `of_early_step`). -/
private def senderIdxOk (c κ : ℕ) : SimSenderPhase → Prop
  | .rotSend _ idx | .waitRecvRot _ idx => idx < numRots κ
  | .coinCommit _ idx | .waitCoinR _ idx | .coinOpen _ idx
  | .auditVerify _ idx | .waitDelta _ idx => idx < numPairs κ
  | .openAlign _ j => 1 ≤ j ∧ j < majWidth κ
  | .verifyZ _ j => j < majWidth κ
  | .verifyCirc _ g => g < (majCircuit κ).gates.length
  | .waitFinal _ slotC _ _ => slotC < c
  | _ => True

/-- Non-dependent condition helpers for `SenderSlotInv.of_early_step`. -/
private def senderWaitCRCond (κ pIdx : ℕ) : SimSenderPhase → Prop
  | .waitCoinR _ idx => pIdx < idx
  | ph => 5 ≤ ph.stage ∧ pIdx < numPairs κ

private def senderAfterRotCond (rIdx : ℕ) : SimSenderPhase → Prop
  | .waitRecvRot _ idx => rIdx < idx
  | ph => 3 ≤ ph.stage ∧ ph ≠ .aborted

private def senderCRSyncCond (tr : SlotTrack) (pIdx : ℕ) : SimSenderPhase → Prop
  | .waitCoinR _ idx => pIdx < idx
  | .aborted => pIdx < tr.sOpenedCoin
  | ph => 5 ≤ ph.stage

/-- Reused `SenderSlotInv` transition for all four early sender phases (`rotSend`, `waitRecvRot`,
`coinCommit`, `waitCoinR`), where `sOpenedCoin = 0`, `sOpenedAlign = 1`, `sOpenedE = false`, and
`next.stage ≤ 5`. -/
private theorem SenderSlotInv.of_early_step {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS0 : SenderSlotInv C c oc κ sender otId sim ideal track)
    {d d' : SimSenderData} {next : SimSenderPhase} {tr' : SlotTrack}
    (hOldData : (sim.simSender sender otId).data? = some d)
    (hOldStage : (sim.simSender sender otId).stage ≤ 4)
    (hPh' : sim'.simSender sender otId = next)
    (hNextData : next.data? = some d') (hNextStage : next.stage ≤ 5)
    (hSubEq : d'.slot0 = d.slot0 ∧ d'.slot1 = d.slot1 ∧ d'.slotOut = d.slotOut)
    (hAl0 : d'.align0 0 = false ∧ d'.align1 0 = false)
    (hAnn : sim'.simSenderAnn sender otId = sim.simSenderAnn sender otId)
    (hRB : sim'.simHCom.hcom.bank (1 - sender) = sim.simHCom.hcom.bank (1 - sender))
    (hSBOpen : (sim'.simHCom.hcom.bank sender).opened = (sim.simHCom.hcom.bank sender).opened)
    (hTr0 : tr'.sOpenedCoin = 0 ∧ tr'.sOpenedAlign = 1 ∧ tr'.sOpenedE = false ∧
      tr'.sAlign0 0 = false ∧ tr'.sAlign1 0 = false ∧
      tr'.rFailedAny = (track sender otId).rFailedAny ∧
      tr'.rBadBlock = (track sender otId).rBadBlock ∧ tr'.pivot = (track sender otId).pivot)
    (hIdx : senderIdxOk c κ next)
    (hNextCoin : ∀ d0 idx0, next = .coinOpen d0 idx0 → idx0 = 0)
    (hCR : ∀ pIdx, senderWaitCRCond κ pIdx next → d'.cRBits pIdx = tr'.sCR pIdx)
    (hAfter : (1 - sender) ∈ C → ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
      senderAfterRotCond (rotIdx κ j k side) next →
      ((sim.simHCom.hcom.bank (1 - sender)).bits (bSlot c κ otId j k side)).isSome = true ∧
      ((sim.simHCom.hcom.bank (1 - sender)).bits (ySlot c κ otId j k side)).isSome = true)
    (hCRSync : (1 - sender) ∉ C → ∀ pIdx < numPairs κ,
      senderCRSyncCond tr' pIdx next →
      sim'.simSentCoinR sender otId pIdx = some (tr'.sCR pIdx)) :
    SenderSlotInv C c oc κ sender otId sim' ideal (track.set sender otId tr') := by
  have hOldNe : sim.simSender sender otId ≠ .idle ∧ sim.simSender sender otId ≠ .aborted ∧
      ∀ sc sl, sim.simSender sender otId ≠ .done sc sl := by
    cases h0 : sim.simSender sender otId <;>
      simp only [h0, SimSenderPhase.data?, SimSenderPhase.stage] at hOldData hOldStage ⊢ <;>
      first | (cases hOldData; done) | omega | exact ⟨by simp, by simp, fun _ _ => by simp⟩
  have hAnnSome := hS0.annSome_of_ne_idle hOldNe.1
  have hDoneF := hS0.notDelivered_of_ne_done hOldNe.2.2
  have hAbF := hS0.notAborted_of_ne_aborted hOldNe.2.1
  have hCoin0 : (track sender otId).sOpenedCoin = 0 := by
    have hEq := hS0.sOpenedCoinEq
    cases h0 : sim.simSender sender otId <;>
      simp only [h0, SimSenderPhase.stage] at hEq hOldStage <;> first | exact hEq | omega
  have hAl1 : (track sender otId).sOpenedAlign = 1 := by
    have hEq := hS0.sOpenedAlignEq
    cases h0 : sim.simSender sender otId <;>
      simp only [h0, SimSenderPhase.stage] at hEq hOldStage <;> first | exact hEq | omega
  have hEF : (track sender otId).sOpenedE = false := by
    have hEq := hS0.sOpenedEEq
    cases h0 : sim.simSender sender otId <;>
      simp only [h0, SimSenderPhase.stage] at hEq hOldStage <;> first | exact hEq | omega
  have hNextNe : next ≠ .idle ∧ next ≠ .aborted ∧ (∀ sc sl, next ≠ .done sc sl) ∧
      (∀ d1 sc e0 e1, next ≠ .waitFinal d1 sc e0 e1) ∧ senderVerZLim κ next = 0 ∧
      senderVerCircLim κ next = 0 := by
    cases next <;> simp only [SimSenderPhase.data?, SimSenderPhase.stage, senderVerZLim,
      senderVerCircLim] at hNextData hNextStage ⊢ <;>
      first | (cases hNextData; done) | omega |
        exact ⟨by simp, by simp, fun _ _ => by simp, fun _ _ _ _ => by simp, trivial, trivial⟩
  have hTrSelf : (track.set sender otId tr') sender otId = tr' := by simp [MidTrack.set]
  refine
    { annMatch := fun sub h => by
        rw [hAnn] at h
        exact hS0.annMatch sub h
      idealSubValid := hS0.idealSubValid
      idleIff := by
        rw [hPh', hAnn]
        simp [hNextNe.1, hAnnSome]
      dataSub := fun d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1
        subst hd1
        have hSub := hS0.dataSub d hOldData
        rwa [hSubEq.1, hSubEq.2.1, hSubEq.2.2]
      doneIff := fun sc sl => by
        rw [hPh']
        simp [hNextNe.2.2.1 sc sl, hDoneF]
      delHasSub := hS0.delHasSub
      abortedIff := by
        rw [hPh']
        simp [hNextNe.2.1, hAbF]
      notBothDoneAborted := hS0.notBothDoneAborted
      idxBounds := by
        rw [hPh']
        cases next <;> exact hIdx
      sOpenedCoinEq := by
        rw [hPh', hTrSelf]
        cases next <;>
          simp only [SimSenderPhase.data?, SimSenderPhase.stage] at hNextData hNextStage ⊢ <;>
          first | (cases hNextData; done) | omega | (rw [hNextCoin _ _ rfl]; exact hTr0.1)
      sOpenedAlignEq := by
        rw [hPh', hTrSelf]
        cases next <;>
          simp only [SimSenderPhase.data?, SimSenderPhase.stage] at hNextData hNextStage ⊢ <;>
          first | (cases hNextData; done) | omega
      sOpenedEEq := by
        rw [hPh', hTrSelf]
        cases next <;>
          simp only [SimSenderPhase.data?, SimSenderPhase.stage] at hNextData hNextStage ⊢ <;>
          first | (cases hNextData; done) | omega | exact hTr0.2.2.1
      sAlignZero := by simpa only [hTrSelf] using ⟨hTr0.2.2.2.1, hTr0.2.2.2.2.1⟩
      trackDataMatch := fun d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1
        subst hd1
        rw [hPh', hTrSelf]
        exact ⟨fun _ h => by omega, fun pIdx h => hCR pIdx (by cases next <;> exact h),
          fun _ h => by cases next <;> simp only [SimSenderPhase.stage] at hNextStage h <;> omega,
          hAl0.1, hAl0.2, hTr0.2.2.2.1, hTr0.2.2.2.2.1, fun _ _ _ => by omega⟩
      waitFinalMatch := fun d1 sc e0 e1 h => by
        rw [hPh'] at h
        exact absurd h (hNextNe.2.2.2.1 d1 sc e0 e1)
      noEscapeRecv := fun hC => by
        rw [hTrSelf]
        have hEq : escapeRecv κ tr' = escapeRecv κ (track sender otId) := by
          simp only [escapeRecv, rBadCount, missingPivot, remFlip, hTr0.1, hCoin0,
            hTr0.2.2.2.2.2.1, hTr0.2.2.2.2.2.2.1, hTr0.2.2.2.2.2.2.2]
          rfl
        rw [hEq]
        exact hS0.noEscapeRecv hC
      afterWaitRecvRot := fun hC j hj k hk side h => by
        rw [hPh', hTrSelf] at h
        rw [hRB]
        rcases h with h | h
        · exact hAfter hC j hj k hk side (by cases next <;> exact h)
        · omega
      rFailedAnyWitness := fun hC hF => by
        rw [hTrSelf, hTr0.2.2.2.2.2.1] at hF
        obtain ⟨_, hp, _⟩ := hS0.rFailedAnyWitness hC hF
        omega
      corruptRecvDeltaOpened := fun _ hP => by
        rw [hTrSelf] at hP
        rcases hP with hP | hP <;> simp [hTr0.2.1, hTr0.2.2.1] at hP
      pivotValid := fun hC j hj k hk => by
        rw [hTrSelf, hTr0.2.2.2.2.2.2.2] at hk
        have := (hS0.pivotValid hC j hj k hk).2.1
        omega
      corruptRecvCoinOpenTrack := fun _ _ h => by
        rw [hTrSelf] at h
        omega
      corruptRecvAudPassed := fun _ _ _ h => by
        rw [hPh'] at h
        cases next <;> simp only [SimSenderPhase.stage] at hNextStage h <;> omega
      corruptRecvNoFailAfterAudit := fun _ h => by
        rw [hPh'] at h
        omega
      corruptRecvVerZ := fun _ _ _ _ hj => by
        rw [hPh', hNextNe.2.2.2.2.1] at hj
        omega
      corruptRecvAlignMatch := fun _ _ _ _ _ h2 => by
        rw [hTrSelf] at h2
        omega
      corruptRecvVerCirc := fun _ _ _ _ _ hg => by
        rw [hPh', hNextNe.2.2.2.2.2] at hg
        omega
      corruptRecvNoEarlySub := fun hC _ => hS0.corruptRecvNoEarlySub hC (by omega)
      honestAudOpened := fun _ _ h => by
        rw [hTrSelf] at h
        omega
      honestCSOpenDom := fun pIdx hpIdx v hv => by
        rw [hSBOpen] at hv
        have := (hS0.honestCSOpenDom pIdx hpIdx v hv).1
        omega
      honestCRSync := fun hNC pIdx hpIdx h => by
        rw [hPh'] at h
        rw [hTrSelf] at h ⊢
        exact hCRSync hNC pIdx hpIdx (by cases next <;> exact h)
      noEarlyEOpen := fun surv0 delta0 br sl hsl _ => by
        rw [hSBOpen]
        exact hS0.noEarlyEOpen surv0 delta0 br sl hsl (by omega)
      honestEOpened := fun d1 sc e0 e1 h => by
        rw [hPh'] at h
        exact absurd h (hNextNe.2.2.2.1 d1 sc e0 e1)
      honestAlignOpenDom := fun hNC s0 d0 br j hj1 hj2 v hv => by
        rw [hSBOpen] at hv
        have := (hS0.honestAlignOpenDom hNC s0 d0 br j hj1 hj2 v hv).1
        omega
      honestEOpenDom := fun hNC s0 d0 br sl hsl v hv => by
        rw [hSBOpen] at hv
        have := (hS0.honestEOpenDom hNC s0 d0 br sl hsl v hv).1
        rw [hEF] at this
        cases this }

/-- Shared `GoodInv` wrapper for honest-sender scratch-commit steps (`rotSend` and `coinCommit`). -/
private theorem goodInv_sender_earlyCommit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {next : SimSenderPhase}
    (hPhSelf : sim'.simSender sender otId = next) (hNextStage : next.stage ≤ 4)
    (hPhNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → sim'.simSender s' ot' = sim.simSender s' ot')
    (hAnn : sim'.simSenderAnn = sim.simSenderAnn ∧ sim'.simRecvAnn = sim.simRecvAnn)
    (hRest : sim'.simRecv = sim.simRecv ∧ sim'.simSentCoinR = sim.simSentCoinR ∧
      sim'.simABits = sim.simABits ∧ sim'.simHCom.andSlots = sim.simHCom.andSlots)
    (hBankNe : ∀ q ≠ sender, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q)
    (hBitsExt : ∀ x, ((sim.simHCom.hcom.bank sender).bits x).isSome = true →
      (sim'.simHCom.hcom.bank sender).bits x = (sim.simHCom.hcom.bank sender).bits x)
    (hRecvWin : ∀ ot' off, 5 * numPairs κ ≤ off → off < comOTStride κ →
      (sim'.simHCom.hcom.bank sender).bits (otBase (cap κ) κ ot' + off) =
        (sim.simHCom.hcom.bank sender).bits (otBase (cap κ) κ ot' + off))
    (hOpenEq : (sim'.simHCom.hcom.bank sender).opened = (sim.simHCom.hcom.bank sender).opened)
    (hFOTNe : ∀ s' ot' j' k' side', s' ≠ sender ∨ ot' ≠ otId →
      sim'.simFOT s' ⟨ot', j', k', side'⟩ = sim.simFOT s' ⟨ot', j', k', side'⟩)
    (hFOTSend : ∀ j' k' side',
      ((sim.simFOT sender ⟨otId, j', k', side'⟩).getD {}).senderMsgs.isSome = true →
      ((sim'.simFOT sender ⟨otId, j', k', side'⟩).getD {}).senderMsgs =
        ((sim.simFOT sender ⟨otId, j', k', side'⟩).getD {}).senderMsgs)
    (hBankSelf : BankRel C (cap κ) (otCap κ) κ sender sim' ideal)
    (hFot : FotRel C (cap κ) (otCap κ) κ sim' track)
    (hSSelf : SenderSlotInv C (cap κ) (otCap κ) κ sender otId sim' ideal track) :
    GoodInv C cap otCap κ sim' ideal track := by
  have hBExtAll : ∀ q x, ((sim.simHCom.hcom.bank q).bits x).isSome = true →
      (sim'.simHCom.hcom.bank q).bits x = (sim.simHCom.hcom.bank q).bits x := fun q x hx => by
    by_cases hqs : q = sender
    · subst hqs
      exact hBitsExt x hx
    · rw [hBankNe q hqs]
  have hOpAll : ∀ q, (sim'.simHCom.hcom.bank q).opened = (sim.simHCom.hcom.bank q).opened :=
    fun q => by
      by_cases hqs : q = sender
      · subst hqs
        exact hOpenEq
      · rw [hBankNe q hqs]
  refine
    { otCapEq := hInv.otCapEq
      bankRel := fun q => by
        by_cases hqs : q = sender
        · subst hqs
          exact hBankSelf
        · exact (hInv.bankRel q).congr (hBankNe q hqs) rfl (congrFun hRest.2.2.2 q) rfl
            (funext fun _ => hPhNe _ _ (Or.inl hqs)) (congrFun hRest.1 (1 - q))
      fotRel := hFot
      senderSlot := fun s' hs' ot' hot' => by
        by_cases hEq : s' = sender ∧ ot' = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact hSSelf
        · exact (hInv.senderSlot s' hs' ot' hot').of_bank_monotone (hPhNe _ _ (not_and_or.mp hEq))
            (congrFun (congrFun hAnn.1 s') ot') (congrFun (congrFun hRest.2.1 s') ot')
            (congrFun (congrFun hRest.2.2.1 s') ot')
            (fun j' k' side' => hFOTNe s' ot' j' k' side' (not_and_or.mp hEq)) rfl rfl
            (fun _ _ => rfl) (fun _ _ => rfl) (hBExtAll (1 - s'))
            (fun _ _ _ _ ho => by rw [hOpAll]; exact ho) (fun _ _ _ => congrFun (hOpAll _) _)
            (fun _ _ => congrFun (hOpAll _) _) (fun _ _ _ _ h => by rw [hRest.2.2.2]; exact h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs' hC hot' hPast)
      recvSlot := fun s' hr' ot' hot' => by
        by_cases hEq : s' = sender ∧ ot' = otId
        · rcases hEq with ⟨rfl, rfl⟩
          have hR0 := hInv.recvSlot s' hr' ot' hot'
          let simM : ComOTSimState := { sim' with simSender := sim.simSender }
          have hR1 := hR0.of_other_open (sim₂ := simM) (congrFun (congrFun hRest.1 s') ot')
            (congrFun (congrFun hAnn.2 s') ot') rfl (congrFun (congrFun hRest.2.1 s') ot')
            hFOTSend rfl rfl (fun _ _ => rfl) (hBExtAll s')
            (fun _ _ => congrFun (hOpAll _) _) (fun _ _ => congrFun (hOpAll _) _)
            (fun _ _ _ hy => by rw [hBankNe (1 - s') (by omega)] at hy; exact hy)
          exact { hR1 with honestPairSync := fun hNC dR hdR pIdx hpIdx =>
            ⟨(hR1.honestPairSync hNC dR hdR pIdx hpIdx).1,
             (hR1.honestPairSync hNC dR hdR pIdx hpIdx).2.1,
             fun _ _ hst => by rw [hPhSelf] at hst; omega⟩ }
        · exact (hInv.recvSlot s' hr' ot' hot').of_other_open
            (congrFun (congrFun hRest.1 s') ot') (congrFun (congrFun hAnn.2 s') ot')
            (hPhNe _ _ (not_and_or.mp hEq)) (congrFun (congrFun hRest.2.1 s') ot')
            (fun j' k' side' _ => by rw [hFOTNe s' ot' j' k' side' (not_and_or.mp hEq)]) rfl rfl
            (fun _ _ => rfl) (hBExtAll s') (fun _ _ => congrFun (hOpAll _) _)
            (fun _ _ => congrFun (hOpAll _) _) (fun off hlo hhi hy => by
              by_cases h1 : 1 - s' = sender
              · rw [h1] at hy ⊢; rw [hRecvWin ot' off hlo hhi] at hy; exact hy
              · rw [hBankNe (1 - s') h1] at hy; exact hy)
      corruptSenderIdle := fun s' hC ot' => by
        rw [hPhNe _ _ (Or.inl fun h => hs (h ▸ hC)), hAnn.1]
        exact hInv.corruptSenderIdle s' hC ot'
      corruptRecvIdle := fun s' hC ot' => by
        rw [hRest.1, hAnn.2, hRest.2.1]
        exact hInv.corruptRecvIdle s' hC ot'
      outOfRangeIdle := fun s' ot' hge => by
        have ho := hInv.outOfRangeIdle s' ot' hge
        rw [hPhNe _ _ (Or.inr (by omega)), hRest.1, hAnn.1, hAnn.2, hRest.2.1]
        exact ho }

/-! ### Early sender phases: `rotSend`, `waitRecvRot`, `coinCommit`, `deliverCoinR` -/

private theorem SenderSlotInv.of_early_sameData {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sender : Fin 2} {otId : ℕ} {sim sim' : ComOTSimState} {ideal : ComOTState}
    {track : MidTrack} {d : SimSenderData} {next : SimSenderPhase}
    (hS0 : SenderSlotInv C c oc κ sender otId sim ideal track)
    (hData0 : (sim.simSender sender otId).data? = some d)
    (hStage0 : (sim.simSender sender otId).stage ≤ 4)
    (hPh' : sim'.simSender sender otId = next) (hData' : next.data? = some d)
    (hStage' : next.stage ≤ 4)
    (hAnn : sim'.simSenderAnn sender otId = sim.simSenderAnn sender otId)
    (hBankR : sim'.simHCom.hcom.bank (1 - sender) = sim.simHCom.hcom.bank (1 - sender))
    (hBankS : (sim'.simHCom.hcom.bank sender).opened = (sim.simHCom.hcom.bank sender).opened)
    (hCoin0 : (track sender otId).sOpenedCoin = 0)
    (hAl1 : (track sender otId).sOpenedAlign = 1)
    (hEF : (track sender otId).sOpenedE = false)
    (hIdx : senderIdxOk c κ next)
    (hCR : ∀ pIdx, senderWaitCRCond κ pIdx next → d.cRBits pIdx = (track sender otId).sCR pIdx)
    (hAfter : (1 - sender) ∈ C → ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
      senderAfterRotCond (rotIdx κ j k side) next →
      ((sim.simHCom.hcom.bank (1 - sender)).bits (bSlot c κ otId j k side)).isSome = true ∧
      ((sim.simHCom.hcom.bank (1 - sender)).bits (ySlot c κ otId j k side)).isSome = true)
    (hCRSync : (1 - sender) ∉ C → ∀ pIdx < numPairs κ,
      senderCRSyncCond (track sender otId) pIdx next →
      sim'.simSentCoinR sender otId pIdx = some ((track sender otId).sCR pIdx)) :
    SenderSlotInv C c oc κ sender otId sim' ideal track := by
  have hT0 := hS0.trackDataMatch d hData0
  rw [← MidTrack.set_self_eq track sender otId]
  exact hS0.of_early_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    hData0 hStage0 hPh' hData' (by omega) ⟨rfl, rfl, rfl⟩ ⟨hT0.2.2.2.1, hT0.2.2.2.2.1⟩
    hAnn hBankR hBankS ⟨hCoin0, hAl1, hEF, hS0.sAlignZero.1, hS0.sAlignZero.2, rfl, rfl, rfl⟩
    hIdx (fun _ _ h => by subst h; simp [SimSenderPhase.stage] at hStage') hCR hAfter hCRSync

private theorem scratchOcc_sender_ne_aborted (κ : ℕ) {sPh : SimSenderPhase} (hAb : sPh ≠ .aborted)
    (rPh : SimRecvPhase) (off : ℕ) :
    (off < 4 * numPairs κ →
      scratchOcc κ sPh rPh off = some (decide (off / 2 < senderRotLim κ sPh))) ∧
    (4 * numPairs κ ≤ off → off < 5 * numPairs κ →
      scratchOcc κ sPh rPh off = some (decide (off - 4 * numPairs κ < senderCSLim κ sPh))) ∧
    (5 * numPairs κ ≤ off → scratchOcc κ sPh rPh off = scratchOcc κ .idle rPh off) := by
  cases sPh with
  | aborted => exact absurd rfl hAb
  | _ =>
    refine ⟨fun h => by simp [scratchOcc, h], fun h1 h2 => ?_, fun h1 => ?_⟩
    · simp [scratchOcc, show ¬(off < 4 * numPairs κ) by omega, h2]
    · simp [scratchOcc, show ¬(off < 4 * numPairs κ) by omega,
        show ¬(off < 5 * numPairs κ) by omega]

private theorem goodInv_senderStep_rotSend {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .rotSend d idx) :
    let j := (decodeRot κ idx).block
    let k := (decodeRot κ idx).idx
    let side := (decodeRot κ idx).side
    let sid : ComOTSid := ⟨otId, j, k, side⟩
    let s1 := (sim.commitSlot sender (a0Slot (cap κ) κ otId j k side) false).commitSlot
      sender (a1Slot (cap κ) κ otId j k side) false
    let st0 := (s1.simFOT sender sid).getD {}
    let st1 := if st0.senderMsgs.isNone then { st0 with senderMsgs := some ⟨false, false⟩ } else st0
    let next := if idx + 1 < numRots κ then .rotSend d (idx + 1) else .waitRecvRot d 0
    GoodInv C cap otCap κ ((s1.setFOT sender sid st1).setSender sender otId next) ideal track := by
  intro j k side sid s1 st0 st1 next
  let sim' := (s1.setFOT sender sid st1).setSender sender otId next
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numRots κ := by simpa [hph] using hS0.idxBounds
  have hdec := decodeRot_lt hidx
  have hRotEq : rotIdx κ j k side = idx := rotIdx_decodeRot κ idx
  have hLim : senderRotLim κ next = idx + 1 := by
    dsimp only [next]
    split_ifs <;> [rfl; (simp only [senderRotLim]; omega)]
  have hNextProps : next ≠ .aborted ∧ senderCSLim κ next = 0 ∧ next.data? = some d ∧
      next.stage ≤ 4 ∧ senderIdxOk (cap κ) κ next ∧ (∀ p, ¬senderWaitCRCond κ p next) ∧
      (∀ rIdx, ¬senderAfterRotCond rIdx next) ∧
      (∀ p, ¬senderCRSyncCond (track sender otId) p next) := by
    dsimp only [next]
    split_ifs with hlt <;>
      simp [SimSenderPhase.data?, SimSenderPhase.stage, senderIdxOk, senderWaitCRCond,
        senderAfterRotCond, senderCRSyncCond, senderCSLim, hlt, numRots_pos κ]
  have hSt0None : ((sim.simFOT sender sid).getD {}).senderMsgs = none := by
    have hOld := hInv.fotRel.honestSenderInRange sender hs sid hot hdec.1 hdec.2
      (by simp [sid, hph])
    simpa [sid, hph, senderRotLim, hRotEq] using hOld
  have hSt1Eq : st1 = { (sim.simFOT sender sid).getD {} with
      senderMsgs := some ⟨false, false⟩ } := by
    simp [st1, st0, s1, ComOTSimState.commitSlot, ComOTSimState.setBank, hSt0None]
  have hSt1DelF : st1.delivered = false := Bool.eq_false_iff.mpr fun hd => by
    rw [hSt1Eq] at hd
    simpa [hSt0None] using (hInv.fotRel.delHasBoth sender sid hd).1
  have hOff : a0Slot (cap κ) κ otId j k side = otBase (cap κ) κ otId + 2 * idx ∧
      a1Slot (cap κ) κ otId j k side = otBase (cap κ) κ otId + (2 * idx + 1) ∧
      2 * idx + 1 < 4 * numPairs κ ∧ 2 * idx + 1 < comOTStride κ := by
    unfold a0Slot a1Slot comOTStride
    unfold numRots at hidx
    rw [hRotEq]
    omega
  have h01None : (sim.simHCom.hcom.bank sender).bits (a0Slot (cap κ) κ otId j k side) = none ∧
      (sim.simHCom.hcom.bank sender).bits (a1Slot (cap κ) κ otId j k side) = none := by
    have hNoneAt : ∀ off, off < 4 * numPairs κ → off / 2 = idx →
        (sim.simHCom.hcom.bank sender).bits (otBase (cap κ) κ otId + off) = none :=
      fun off hlt hdiv =>
        (hInv.bankRel sender).scratch_bit_none hs hot (by unfold comOTStride; omega)
          (by simp [hph, scratchOcc, hlt, hdiv, senderRotLim])
    exact ⟨hOff.1 ▸ hNoneAt (2 * idx) (by omega) (by omega),
      hOff.2.1 ▸ hNoneAt (2 * idx + 1) hOff.2.2.1 (by omega)⟩
  have hFOTNe : ∀ d' sid', d' ≠ sender ∨ sid' ≠ sid → sim'.simFOT d' sid' = sim.simFOT d' sid' :=
    fun d' sid' hne => setFOT_ne s1 sender d' sid sid' st1 hne
  have hPhNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → sim'.simSender s' ot' = sim.simSender s' ot' :=
    fun s' ot' hne => setSender_ne (s1.setFOT sender sid st1) sender s' otId ot' next hne
  have hBankNe : ∀ q ≠ sender, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q := fun q hq => by
    simp [sim', s1, ComOTSimState.setSender, ComOTSimState.setFOT, ComOTSimState.commitSlot,
      ComOTSimState.setBank, Function.update_of_ne hq]
  have hBEq : sim'.simHCom.hcom.bank sender = { sim.simHCom.hcom.bank sender with
      bits := Function.update (Function.update (sim.simHCom.hcom.bank sender).bits
        (a0Slot (cap κ) κ otId j k side) (some false))
        (a1Slot (cap κ) κ otId j k side) (some false) } := by
    simp [sim', s1, ComOTSimState.setSender, ComOTSimState.setFOT, ComOTSimState.commitSlot,
      ComOTSimState.setBank]
  have hExt : ∀ x, ((sim.simHCom.hcom.bank sender).bits x).isSome = true →
      Function.update (Function.update (sim.simHCom.hcom.bank sender).bits
        (a0Slot (cap κ) κ otId j k side) (some false))
        (a1Slot (cap κ) κ otId j k side) (some false) x =
      (sim.simHCom.hcom.bank sender).bits x := fun x hx =>
    (Function.update_of_ne (fun h => by simp [h, h01None.2] at hx) _ _).trans
      (Function.update_of_ne (fun h => by simp [h, h01None.1] at hx) _ _)
  refine goodInv_sender_earlyCommit hInv hs hot (next := next)
    (by simp [ComOTSimState.setSender]) hNextProps.2.2.2.1 hPhNe ⟨rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl⟩ hBankNe
    (fun x hx => (congrFun (congrArg HComState.bits hBEq) x).trans (hExt x hx))
    (fun ot' off hlo hhi =>
      (congrFun (congrArg HComState.bits hBEq) _).trans
        ((Function.update_of_ne (fun heq => by
            have := (otBase_add_inj hhi hOff.2.2.2 (heq.trans hOff.2.1)).2
            omega) _ _).trans
          (Function.update_of_ne (fun heq => by
            have := (otBase_add_inj hhi (by omega) (heq.trans hOff.1)).2
            omega) _ _)))
    (by rw [hBEq])
    (fun s' ot' j' k' side' hne =>
      hFOTNe _ _ (hne.imp id fun h heq => h (congrArg ComOTSid.otId heq)))
    (fun j' k' side' hsm => by
      by_cases hsid : (⟨otId, j', k', side'⟩ : ComOTSid) = sid
      · simp [hsid, hSt0None] at hsm
      · rw [hFOTNe _ _ (Or.inr hsid)])
    ?bank ?fot ?slot
  case bank =>
    refine (hInv.bankRel sender).of_commit_slot_step hs (otId := otId) hBEq rfl
      (fun x hx => by unfold a1Slot a0Slot otBase; update_simp) hExt
      (fun x hx => by
        by_cases h1 : x = a1Slot (cap κ) κ otId j k side
        · exact h1 ▸ a1Slot_lt hot hdec.1 hdec.2
        · rw [Function.update_of_ne h1] at hx
          by_cases h0 : x = a0Slot (cap κ) κ otId j k side
          · exact h0 ▸ a0Slot_lt hot hdec.1 hdec.2
          · exact (hInv.bankRel sender).simBitsLt x
              (by simpa only [Function.update_of_ne h0] using hx))
      (fun x _ _ hne =>
        ⟨(Function.update_of_ne (fun h => hne (by
            rw [h, hOff.2.1]
            exact slotOTId_eq_of_offset hOff.2.2.2)) _ _).trans
          (Function.update_of_ne (fun h => hne (by
            rw [h, hOff.1]
            exact slotOTId_eq_of_offset (by omega))) _ _),
          congrArg (fun p => scratchOcc κ p _ _)
            (setSender_ne _ sender sender otId _ next (Or.inr hne))⟩)
      fun x _ _ _ hDecomp exp hexp => ?_
    simp only [ComOTSimState.setSender, Function.update_self] at hexp
    have hS1R : (s1.setFOT sender sid st1).simRecv = sim.simRecv := rfl
    rw [hS1R] at hexp
    have hScNext := scratchOcc_sender_ne_aborted κ hNextProps.1 (sim.simRecv (1 - sender) otId)
    have hScOld := scratchOcc_sender_ne_aborted κ (sPh := .rotSend d idx) (by simp)
      (sim.simRecv (1 - sender) otId)
    have hHit : ∀ off < 4 * numPairs κ, off / 2 = idx →
        scratchOcc κ next (sim.simRecv (1 - sender) otId) off = some exp → true = exp :=
      fun off hlt hdiv h => by
        rw [(hScNext off).1 hlt, hLim, hdiv] at h
        simpa using h.symm
    by_cases h1 : x = a1Slot (cap κ) κ otId j k side
    · subst h1
      exact Or.inl (by
        simpa only [Function.update_self, Option.isSome_some] using hHit _ hOff.2.2.1 (by omega)
          (by simpa only [hOff.2.1, slotOff_eq_of_offset hOff.2.2.2] using hexp))
    · rw [Function.update_of_ne h1]
      by_cases h0 : x = a0Slot (cap κ) κ otId j k side
      · subst h0
        exact Or.inl (by
          simpa only [Function.update_self, Option.isSome_some] using hHit (2 * idx) (by omega)
            (by omega) (by simpa only [hOff.1,
              slotOff_eq_of_offset (c := cap κ) (κ := κ) (off := 2 * idx) (by omega)] using hexp))
      · rw [Function.update_of_ne h0]
        refine Or.inr ⟨rfl, ?_⟩
        have hneDiv : slotOff (cap κ) κ x / 2 ≠ idx := fun hd =>
          if hmod : slotOff (cap κ) κ x % 2 = 0 then h0 (by omega) else h1 (by omega)
        rw [hph]
        by_cases h4 : slotOff (cap κ) κ x < 4 * numPairs κ
        · rw [(hScNext _).1 h4, hLim] at hexp
          rw [(hScOld _).1 h4, senderRotLim, ← hexp]
          exact congrArg some (decide_eq_decide.mpr (by omega))
        · by_cases h5 : slotOff (cap κ) κ x < 5 * numPairs κ
          · rw [(hScNext _).2.1 (by omega) h5, hNextProps.2.1] at hexp
            rw [(hScOld (slotOff (cap κ) κ x)).2.1 (by omega) h5, senderCSLim]
            exact hexp
          · rw [(hScNext _).2.2 (by omega)] at hexp
            rw [(hScOld (slotOff (cap κ) κ x)).2.2 (by omega)]
            exact hexp
  case fot =>
    refine hInv.fotRel.of_rot_step (dir := sender) (sid := sid) ⟨hot, hdec.1, hdec.2⟩ rfl hFOTNe
      (by simp only [ComOTSimState.setSender, ComOTSimState.setFOT, Function.update_self,
        Option.getD_some, hSt1DelF]) ?_ ?_ ?_
    · intro d' hd' sid' h1 h2 h3 hab
      by_cases hEq : d' = sender ∧ sid'.otId = otId
      · rcases hEq with ⟨rfl, h2'⟩
        simp only [ComOTSimState.setSender, h2', Function.update_self, hLim]
        by_cases hsid : sid' = sid
        · simp [hsid, ComOTSimState.setFOT, hSt1Eq, sid, hRotEq]
        · have hne : rotIdx κ sid'.block sid'.idx sid'.side ≠ idx := fun hr => hsid (by
            have hd := (decodeRot_rotIdx h3 sid'.side).symm.trans (congrArg (decodeRot κ) hr)
            cases sid'
            exact ComOTSid.mk.injEq .. |>.mpr ⟨h2', congrArg RotCoord.block hd,
              congrArg RotCoord.idx hd, congrArg RotCoord.side hd⟩)
          simp only [ComOTSimState.setFOT, Function.update_self, Function.update_of_ne hsid]
          have hOld := hInv.fotRel.honestSenderInRange d' hd' sid' h1 h2 h3 (by simp [h2', hph])
          rw [h2', hph] at hOld
          dsimp only [senderRotLim] at hOld
          change ((sim.simFOT d' sid').getD {}).senderMsgs.isSome = _
          rw [hOld]
          exact decide_eq_decide.mpr (by omega)
      · rw [hPhNe _ _ (not_and_or.mp hEq)] at hab ⊢
        rw [hFOTNe _ _ ((not_and_or.mp hEq).imp id fun h heq => h (congrArg ComOTSid.otId heq))]
        exact hInv.fotRel.honestSenderInRange d' hd' sid' h1 h2 h3 hab
    · intro d' hd' sid' h1 h2 h3 hab
      by_cases hEq : d' = sender ∧ sid' = sid
      · rcases hEq with ⟨rfl, rfl⟩
        have hOld := hInv.fotRel.honestRecvInRange d' hd' sid h1 h2 h3 hab
        have hS1R : s1.simRecv = sim.simRecv := rfl
        exact ⟨by simpa [ComOTSimState.setSender, ComOTSimState.setFOT, hSt1Eq, hS1R] using hOld.1,
          fun _ => by simp [ComOTSimState.setSender, ComOTSimState.setFOT, hSt1Eq]⟩
      · rw [hFOTNe _ _ (not_and_or.mp hEq)]
        exact hInv.fotRel.honestRecvInRange d' hd' sid' h1 h2 h3 hab
    · intro d' hd' ot' hot' j' hj' k' hk' side' β hSome
      rcases hInv.fotRel.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β hSome with
        ⟨hC', hSM', hRC⟩ | ⟨h2, h3⟩
      · by_cases hEq : d' = sender ∧ (⟨ot', j', k', side'⟩ : ComOTSid) = sid
        · rcases hEq with ⟨rfl, hSid⟩
          exact Or.inl ⟨hC', by simp [hSid, ComOTSimState.setSender, ComOTSimState.setFOT, hSt1Eq],
            by simpa [hSid, ComOTSimState.setSender, ComOTSimState.setFOT, hSt1Eq] using hRC⟩
        · rw [hFOTNe _ _ (not_and_or.mp hEq)]
          exact Or.inl ⟨hC', hSM', hRC⟩
      · refine Or.inr ⟨h2, h3.imp id fun ⟨hC', hSide, hβ⟩ => ⟨hC', hSide, ?_⟩⟩
        change β = ((sim'.simHCom.hcom.bank (1 - d')).bits _).getD false
        simpa only [hBankNe (1 - d') (fun h => hs (h ▸ hC'))] using hβ
  case slot =>
    exact hS0.of_early_sameData (d := d) (next := next) (by simp [hph, SimSenderPhase.data?])
      (by simp [hph, SimSenderPhase.stage]) (by simp [ComOTSimState.setSender])
      hNextProps.2.2.1 hNextProps.2.2.2.1 rfl (hBankNe (1 - sender) (by omega))
      (by rw [hBEq]) (by simpa [hph] using hS0.sOpenedCoinEq)
      (by simpa [hph] using hS0.sOpenedAlignEq) (by simpa [hph] using hS0.sOpenedEEq)
      hNextProps.2.2.2.2.1 (fun p h => absurd h (hNextProps.2.2.2.2.2.1 p))
      (fun _ j' _ k' _ s' h => absurd h (hNextProps.2.2.2.2.2.2.1 (rotIdx κ j' k' s')))
      (fun _ p _ h => absurd h (hNextProps.2.2.2.2.2.2.2 p))

private theorem goodInv_senderStep_waitRecvRot {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .waitRecvRot d idx)
    (hBDel : (sim.simHCom.hcom.bank (1 - sender)).comDelivered
      (bSlot (cap κ) κ otId (decodeRot κ idx).block (decodeRot κ idx).idx
        (decodeRot κ idx).side) = true)
    (hYDel : (sim.simHCom.hcom.bank (1 - sender)).comDelivered
      (ySlot (cap κ) κ otId (decodeRot κ idx).block (decodeRot κ idx).idx
        (decodeRot κ idx).side) = true) :
    let next := if idx + 1 < numRots κ then .waitRecvRot d (idx + 1) else .coinCommit d 0
    GoodInv C cap otCap κ (sim.setSender sender otId next) ideal track := by
  intro next
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numRots κ := by simpa [hph] using hS0.idxBounds
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  have hAft : (1 - sender) ∈ C → ∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
      rotIdx κ j k side < idx + 1 →
      ((sim.simHCom.hcom.bank (1 - sender)).bits
        (bSlot (cap κ) κ otId j k side)).isSome = true ∧
      ((sim.simHCom.hcom.bank (1 - sender)).bits
        (ySlot (cap κ) κ otId j k side)).isSome = true := by
    intro hC j hj k hk side hrLt
    by_cases hEq : rotIdx κ j k side = idx
    · have hdec := congrArg (decodeRot κ) hEq
      rw [decodeRot_rotIdx hk] at hdec
      have hbB := (hInv.bankRel (1 - sender)).comDelBits _ hBDel
      have hyB := (hInv.bankRel (1 - sender)).comDelBits _ hYDel
      rw [← hdec] at hbB hyB
      exact ⟨hbB, hyB⟩
    · exact hS0.afterWaitRecvRot hC j hj k hk side (Or.inl (by simp [hph]; omega))
  have hNextProps : next ≠ .aborted ∧ senderRotLim κ next = numRots κ ∧
      senderCSLim κ next = 0 ∧ next.data? = some d ∧ next.stage ≤ 4 ∧
      senderIdxOk (cap κ) κ next ∧ (∀ d' i', next = .coinOpen d' i' → i' = 0) ∧
      (∀ p, ¬senderWaitCRCond κ p next) ∧
      (∀ p, ¬senderCRSyncCond (track sender otId) p next) := by
    dsimp only [next]
    split_ifs with hlt <;>
      simp [senderRotLim, senderCSLim, SimSenderPhase.data?, SimSenderPhase.stage, senderIdxOk,
        senderWaitCRCond, senderCRSyncCond, hlt, numPairs_pos κ]
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_sender_purePhase hInv hs hot next (track sender otId) (by simp [hph])
    hNextProps.1 (by rw [hph]; exact hNextProps.2.1) (by rw [hph]; exact hNextProps.2.2.1)
    rfl (fun _ _ => ⟨rfl, rfl⟩) ?_ ?_
  · exact hS0.of_early_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
      (by simp [hph, SimSenderPhase.data?]) (by simp [hph, SimSenderPhase.stage])
      (by simp [ComOTSimState.setSender]) hNextProps.2.2.2.1
      (Nat.le_succ_of_le hNextProps.2.2.2.2.1)
      ⟨rfl, rfl, rfl⟩ ⟨hT0.2.2.2.1, hT0.2.2.2.2.1⟩ rfl rfl rfl
      ⟨by simpa [hph] using hS0.sOpenedCoinEq, by simpa [hph] using hS0.sOpenedAlignEq,
        by simpa [hph] using hS0.sOpenedEEq, hS0.sAlignZero.1, hS0.sAlignZero.2, rfl, rfl, rfl⟩
      hNextProps.2.2.2.2.2.1 hNextProps.2.2.2.2.2.2.1
      (fun p h => absurd h (hNextProps.2.2.2.2.2.2.2.1 p))
      (fun hC j hj k hk side h => by
        dsimp only [next] at h
        split_ifs at h with hlt
        · exact hAft hC j hj k hk side h
        · have := rotIdx_lt hj hk side
          exact hAft hC j hj k hk side (by omega))
      (fun _ p _ h => absurd h (hNextProps.2.2.2.2.2.2.2.2 p))
  · intro hr
    rw [MidTrack.set_self_eq]
    have hR0 := hInv.recvSlot sender hr otId hot
    exact { hR0 with honestPairSync := fun hNC dR hdR pIdx hpIdx =>
      ⟨(hR0.honestPairSync hNC dR hdR pIdx hpIdx).1,
       (hR0.honestPairSync hNC dR hdR pIdx hpIdx).2.1,
       fun _ _ hst => by
        simp only [ComOTSimState.setSender, Function.update_self] at hst
        omega⟩ }

private theorem goodInv_senderStep_coinCommit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .coinCommit d idx) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let next := if idx + 1 < numPairs κ then .coinCommit d (idx + 1) else .waitCoinR d 0
    GoodInv C cap otCap κ ((sim.commitSlot sender (cSSlot (cap κ) κ otId j k) false).setSender
      sender otId next) ideal track := by
  intro j k next
  let sim' := (sim.commitSlot sender (cSSlot (cap κ) κ otId j k) false).setSender sender otId next
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hS0.idxBounds
  have hdec := decodePair_lt hidx
  have hpEq : pairIdx κ j k = idx := pairIdx_decodePair κ idx
  have hCSLt : cSSlot (cap κ) κ otId j k < cap κ + otCap κ * comOTStride κ :=
    cSSlot_lt hot hdec.1 hdec.2
  have hPhNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → sim'.simSender s' ot' = sim.simSender s' ot' :=
    fun s' ot' hne => setSender_ne (sim.commitSlot sender (cSSlot (cap κ) κ otId j k) false)
      sender s' otId ot' next hne
  have hBankNe : ∀ q ≠ sender, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q := fun q hq => by
    simp [sim', ComOTSimState.setSender, ComOTSimState.commitSlot, ComOTSimState.setBank,
      Function.update_of_ne hq]
  have hCSOff : cSSlot (cap κ) κ otId j k = otBase (cap κ) κ otId + (4 * numPairs κ + idx) := by
    unfold cSSlot
    rw [hpEq]
    omega
  have hStrideCS : 4 * numPairs κ + idx < comOTStride κ := by unfold comOTStride; omega
  have hCSNone : (sim.simHCom.hcom.bank sender).bits (cSSlot (cap κ) κ otId j k) = none :=
    hCSOff ▸ (hInv.bankRel sender).scratch_bit_none hs hot hStrideCS
      (by
        rw [hph]
        simp [scratchOcc, show ¬(4 * numPairs κ + idx < 4 * numPairs κ) by omega,
          show 4 * numPairs κ + idx < 5 * numPairs κ by omega, senderCSLim])
  have hBEq : sim'.simHCom.hcom.bank sender = { sim.simHCom.hcom.bank sender with
      bits := Function.update (sim.simHCom.hcom.bank sender).bits
        (cSSlot (cap κ) κ otId j k) (some false) } := by
    simp [sim', ComOTSimState.setSender, ComOTSimState.commitSlot, ComOTSimState.setBank]
  have hExt : ∀ x, ((sim.simHCom.hcom.bank sender).bits x).isSome = true →
      Function.update (sim.simHCom.hcom.bank sender).bits
        (cSSlot (cap κ) κ otId j k) (some false) x =
      (sim.simHCom.hcom.bank sender).bits x := fun x hx =>
    Function.update_of_ne (fun h => by subst h; simp [hCSNone] at hx) _ _
  have hNextNeAb : next ≠ .aborted := by
    dsimp only [next]
    split_ifs <;> simp
  have hNextRot : senderRotLim κ next = numRots κ := by
    dsimp only [next]
    split_ifs <;> rfl
  have hNextCS : senderCSLim κ next = idx + 1 := by
    dsimp only [next]
    split_ifs with hlt <;> [rfl; (simp only [senderCSLim]; omega)]
  refine goodInv_sender_earlyCommit hInv hs hot (next := next)
    (by simp [ComOTSimState.setSender])
    (by dsimp only [next]; split_ifs <;> simp [SimSenderPhase.stage]) hPhNe ⟨rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl⟩ hBankNe
    (fun x hx => by
      change (sim'.simHCom.hcom.bank sender).bits x = _
      rw [hBEq]
      exact hExt x hx)
    (fun ot' off hlo hhi => by
      have hne : otBase (cap κ) κ ot' + off ≠ cSSlot (cap κ) κ otId j k := fun heq => by
        obtain ⟨_, hoff⟩ := otBase_add_inj hhi hStrideCS (heq.trans hCSOff)
        omega
      change (sim'.simHCom.hcom.bank sender).bits _ = _
      rw [hBEq]
      exact Function.update_of_ne hne _ _)
    (by rw [hBEq]) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?bank ?fot ?slot
  case bank =>
    refine (hInv.bankRel sender).of_commit_slot_step hs (otId := otId) hBEq rfl
      (fun x hx => by unfold cSSlot otBase; update_simp) hExt
      (fun x hx => by
        by_cases h1 : x = cSSlot (cap κ) κ otId j k
        · exact h1 ▸ hCSLt
        · exact (hInv.bankRel sender).simBitsLt x
            (by simpa only [Function.update_of_ne h1] using hx))
      (fun x _ _ hne =>
        ⟨Function.update_of_ne (fun h => hne (by
            rw [h, hCSOff]
            exact slotOTId_eq_of_offset hStrideCS)) _ _,
          by
            rw [setSender_ne _ sender sender otId _ next (Or.inr hne)]
            rfl⟩)
      fun x _ _ _ hDecomp exp hexp => ?_
    simp only [ComOTSimState.setSender, Function.update_self] at hexp
    have hS1R : (sim.commitSlot sender (cSSlot (cap κ) κ otId j k) false).simRecv = sim.simRecv :=
      rfl
    rw [hS1R] at hexp
    have hScNext := scratchOcc_sender_ne_aborted κ hNextNeAb (sim.simRecv (1 - sender) otId)
    have hScOld := scratchOcc_sender_ne_aborted κ (sPh := .coinCommit d idx) (by simp)
      (sim.simRecv (1 - sender) otId)
    by_cases hxEq : x = cSSlot (cap κ) κ otId j k
    · left
      subst hxEq
      rw [Function.update_self]
      rw [hCSOff, slotOff_eq_of_offset hStrideCS,
        (hScNext _).2.1 (by omega) (by omega), hNextCS] at hexp
      simpa [show 4 * numPairs κ + idx - 4 * numPairs κ = idx by omega] using hexp.symm
    · right
      rw [Function.update_of_ne hxEq]
      refine ⟨rfl, ?_⟩
      have hneOff : slotOff (cap κ) κ x ≠ 4 * numPairs κ + idx := fun ho => hxEq (by
        rw [hCSOff, ← ho]
        exact hDecomp.symm)
      rw [hph]
      by_cases h4 : slotOff (cap κ) κ x < 4 * numPairs κ
      · rw [(hScNext _).1 h4, hNextRot] at hexp
        rw [(hScOld (slotOff (cap κ) κ x)).1 h4]
        exact hexp
      · by_cases h5 : slotOff (cap κ) κ x < 5 * numPairs κ
        · rw [(hScNext _).2.1 (by omega) h5, hNextCS] at hexp
          rw [(hScOld (slotOff (cap κ) κ x)).2.1 (by omega) h5, senderCSLim, ← hexp]
          exact congrArg some (decide_eq_decide.mpr (by omega))
        · rw [(hScNext _).2.2 (by omega)] at hexp
          rw [(hScOld (slotOff (cap κ) κ x)).2.2 (by omega)]
          exact hexp
  case fot =>
    refine
      { hInv.fotRel with
        honestSenderInRange := fun d' hd' sid' h1 h2 h3 hab => by
          by_cases hEq : d' = sender ∧ sid'.otId = otId
          · rcases hEq with ⟨rfl, h2'⟩
            have hRot : senderRotLim κ next = numRots κ := by
              dsimp only [next]
              split_ifs <;> rfl
            simp only [ComOTSimState.setSender, h2', Function.update_self, hRot]
            have hOld := hInv.fotRel.honestSenderInRange d' hd' sid' h1 h2 h3 (by simp [h2', hph])
            rw [h2', hph] at hOld
            dsimp only [senderRotLim] at hOld
            exact hOld
          · rw [hPhNe _ _ (not_and_or.mp hEq)] at hab ⊢
            exact hInv.fotRel.honestSenderInRange d' hd' sid' h1 h2 h3 hab
        simABitsKnown := fun d' hd' ot' hot' j' hj' k' hk' side' β hSome => by
          rcases hInv.fotRel.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β hSome with
            h1 | ⟨h2, h3⟩
          · exact Or.inl h1
          · refine Or.inr ⟨h2, h3.imp id fun ⟨hC', hSide, hβ⟩ => ⟨hC', hSide, ?_⟩⟩
            rw [hBankNe (1 - d') (fun h => hs (h ▸ hC'))]
            exact hβ }
  case slot =>
    exact hS0.of_early_sameData (d := d) (next := next) (by simp [hph, SimSenderPhase.data?])
      (by simp [hph, SimSenderPhase.stage]) (by simp [ComOTSimState.setSender])
      (by dsimp only [next]; split_ifs <;> rfl)
      (by dsimp only [next]; split_ifs <;> simp [SimSenderPhase.stage])
      rfl (hBankNe (1 - sender) (by omega)) (by rw [hBEq])
      (by simpa [hph] using hS0.sOpenedCoinEq) (by simpa [hph] using hS0.sOpenedAlignEq)
      (by simpa [hph] using hS0.sOpenedEEq)
      (by dsimp only [next]; split_ifs with hlt <;> simp [senderIdxOk, hlt, numPairs_pos κ])
      (fun _ h => by
        dsimp only [next] at h
        split_ifs at h <;> simp [senderWaitCRCond, SimSenderPhase.stage] at h)
      (fun hC j' hj' k' hk' side' _ =>
        hS0.afterWaitRecvRot hC j' hj' k' hk' side' (Or.inl (by simp [hph, SimSenderPhase.stage])))
      (fun _ _ _ h => by
        dsimp only [next] at h
        split_ifs at h <;> simp [senderCRSyncCond, SimSenderPhase.stage] at h)

private theorem goodInv_deliverCoinR_step {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ} (bit : Bool)
    (hph : sim.simSender sender otId = .waitCoinR d idx)
    (hAuth : (1 - sender) ∉ C → sim.simSentCoinR sender otId idx = some bit) :
    let d' : SimSenderData := { d with cRBits := Function.update d.cRBits idx bit }
    let next := if idx + 1 < numPairs κ then .waitCoinR d' (idx + 1) else .coinOpen d' 0
    let tr' := { track sender otId with sCR := Function.update (track sender otId).sCR idx bit }
    GoodInv C cap otCap κ (sim.setSender sender otId next) ideal (track.set sender otId tr') := by
  intro d' next tr'
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hS0.idxBounds
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  have hCoin0 : (track sender otId).sOpenedCoin = 0 := by simpa [hph] using hS0.sOpenedCoinEq
  have hCRMatch : ∀ pIdx < idx + 1, d'.cRBits pIdx = tr'.sCR pIdx := fun pIdx hpLt => by
    by_cases hpi : pIdx = idx
    · subst hpi
      simp [d', tr']
    · simp only [d', tr', Function.update_of_ne hpi]
      exact hT0.2.1 pIdx (by simp [hph]; omega)
  have hCRSync' : (1 - sender) ∉ C → ∀ pIdx < numPairs κ, pIdx < idx + 1 →
      sim.simSentCoinR sender otId pIdx = some (tr'.sCR pIdx) := fun hNC pIdx hpIdx hpLt => by
    by_cases hpi : pIdx = idx
    · subst hpi
      simp [tr', hAuth hNC]
    · simp only [tr', Function.update_of_ne hpi]
      exact hS0.honestCRSync hNC pIdx hpIdx (by simp [hph]; omega)
  refine goodInv_sender_purePhase hInv hs hot next tr' (by simp [hph])
    (by dsimp only [next]; split_ifs <;> simp)
    (by rw [hph]; dsimp only [next]; split_ifs <;> rfl)
    (by rw [hph]; dsimp only [next]; split_ifs <;> rfl) rfl
    (fun _ h => by
      dsimp only [tr'] at h
      omega) ?_ ?_
  · exact hS0.of_early_step (d := d) (d' := d') (next := next) (tr' := tr')
      (by simp [hph, SimSenderPhase.data?]) (by simp [hph, SimSenderPhase.stage])
      (by simp [ComOTSimState.setSender]) (by dsimp only [next]; split_ifs <;> rfl)
      (by dsimp only [next]; split_ifs <;> simp [SimSenderPhase.stage])
      ⟨rfl, rfl, rfl⟩ ⟨hT0.2.2.2.1, hT0.2.2.2.2.1⟩ rfl rfl rfl
      ⟨hCoin0, by simpa [hph] using hS0.sOpenedAlignEq, by simpa [hph] using hS0.sOpenedEEq,
        hS0.sAlignZero.1, hS0.sAlignZero.2, rfl, rfl, rfl⟩
      (by
        dsimp only [next]
        split_ifs with hlt
        · exact hlt
        · exact numPairs_pos κ)
      (fun _ _ h => by
        dsimp only [next] at h
        split_ifs at h
        cases h
        rfl)
      (fun pIdx h => by
        dsimp only [next] at h
        split_ifs at h with hlt
        · exact hCRMatch pIdx h
        · dsimp only [senderWaitCRCond] at h
          exact hCRMatch pIdx (by omega))
      (fun hC j' hj' k' hk' side' _ => hS0.afterWaitRecvRot hC j' hj' k' hk' side'
        (Or.inl (by simp [hph, SimSenderPhase.stage])))
      (fun hNC pIdx hpIdx h => by
        dsimp only [next] at h
        split_ifs at h with hlt
        · exact hCRSync' hNC pIdx hpIdx h
        · exact hCRSync' hNC pIdx hpIdx (by omega))
  · intro hr
    have hR0 := hInv.recvSlot sender hr otId hot
    exact
      { hR0 with
        rCoinSentEq := by
          simpa only [MidTrack.set, Function.update_self, tr', ComOTSimState.setSender] using
            hR0.rCoinSentEq
        rAuditedEq := fun hNC => by
          simpa only [MidTrack.set, Function.update_self, tr', ComOTSimState.setSender] using
            hR0.rAuditedEq hNC
        rOpenedDeltaEq := by
          simpa only [MidTrack.set, Function.update_self, tr', ComOTSimState.setSender] using
            hR0.rOpenedDeltaEq
        rOpenedDEq := by
          simpa only [MidTrack.set, Function.update_self, tr', ComOTSimState.setSender] using
            hR0.rOpenedDEq
        rAlignZero := by simpa only [MidTrack.set, Function.update_self, tr'] using hR0.rAlignZero
        sentCoinRDom := fun p => by
          simpa only [MidTrack.set, Function.update_self, tr', ComOTSimState.setSender] using
            hR0.sentCoinRDom p
        trackDataMatch := fun dR hdR => by
          simpa only [MidTrack.set, Function.update_self, tr', ComOTSimState.setSender] using
            hR0.trackDataMatch dR hdR
        noEscapeSend := fun hC => absurd hC hs
        afterRotRecv := fun j' hj' k' hk' s' h =>
          hR0.afterRotRecv j' hj' k' hk' s'
            (by
              simpa only [MidTrack.set, Function.update_self, tr', ComOTSimState.setSender] using h)
        afterWaitCoinS := fun hC => absurd hC hs
        corruptSendCoinTrack := fun hC => absurd hC hs
        sFailedAnyWitness := fun hC => absurd hC hs
        corruptSendAudPassed := fun hC => absurd hC hs
        corruptSendNoFailAfterAudit := fun hC => absurd hC hs
        corruptSenderNoEarlySub := fun hC => absurd hC hs
        honestPairSync := fun _ dR hdR pIdx hpIdx => by
          have := (hR0.honestPairSync hs dR hdR pIdx hpIdx).1
          omega
        rDeltaOpened := fun pIdx hp => by
          simpa only [MidTrack.set, Function.update_self, tr', ComOTSimState.setSender] using
            hR0.rDeltaOpened pIdx (by simpa only [MidTrack.set, Function.update_self, tr'] using hp)
        rDBitOpened := fun hD => by
          simpa only [MidTrack.set, Function.update_self, tr', ComOTSimState.setSender] using
            hR0.rDBitOpened (by simpa only [MidTrack.set, Function.update_self, tr'] using hD)
        noEarlyFinalOpen := fun sOut sC e0 e1 hlt hSt =>
          hR0.noEarlyFinalOpen sOut sC e0 e1 hlt
            (by simpa [MidTrack.set, tr', ComOTSimState.setSender] using hSt)
        rDeltaOpenDom := fun j hj k hk side v hv => by
          simpa only [MidTrack.set, Function.update_self, tr', ComOTSimState.setSender] using
            hR0.rDeltaOpenDom j hj k hk side v hv
        rDOpenDom := fun sc hsc v hv => by
          simpa only [MidTrack.set, Function.update_self, tr', ComOTSimState.setSender] using
            hR0.rDOpenDom sc hsc v hv }

/-- `midInv` is preserved under outer `deliverCoinR` network queries. -/
theorem midInv_step_deliverCoinR (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId : ℕ) (bit : Bool) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
      (.inr (.inr (.outer (.deliverCoinR sender otId bit))))).run s)).support) :
    midInv cap otCap κ C y.2 := by
  refine midInv_outer_party_step (.deliverCoinR sender otId bit) sender s hs y hy
    (simHandleDeliverCoinR C (otCap κ) κ sender otId bit)
    (fun _ => rfl) (fun _ _ hC => ⟨rfl, by simp [updateTrack, hC]⟩)
    fun sim ideal track hs hC _ sim' ideal' hx _ => ?_
  obtain ⟨s1, hs1Run, hInv1, _, _, _, hCR1, hS1, _⟩ := runWith_simSyncOT_ext hs sender otId
  simp only [simHandleDeliverCoinR, ProbOracleComp.runWith_bind, hs1Run, PMF.pure_bind] at hx
  cases hph1 : s1.simSender sender otId with
  | waitCoinR d idx =>
    have hph0 : sim.simSender sender otId = .waitCoinR d idx := by
      rcases hS1 with hEq | ⟨_, _, hRS⟩
      · rw [← hEq, hph1]
      · rw [hph1] at hRS; cases hRS
    have hot : otId < otCap κ := by
      by_contra hge; rw [(hs.outOfRangeIdle sender otId (by omega)).1] at hph0; cases hph0
    simp only [hph1] at hx
    by_cases hAuth : (if (1 - sender) ∈ C then true
        else s1.simSentCoinR sender otId idx == some bit) = true
    · simp only [hAuth, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0, ← hCR1,
        hAuth]
      exact goodInv_deliverCoinR_step hInv1 hC hot bit hph1 (fun hNC => by
        simpa [hNC] using hAuth)
    · simp only [hAuth, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0, ← hCR1,
        hAuth, Bool.false_eq_true]
      exact hInv1
  | _ =>
    have hNotWCR : ∀ d idx, sim.simSender sender otId ≠ .waitCoinR d idx := fun d idx h0 => by
      rcases hS1 with hEq | ⟨hId, _⟩
      · rw [hph1, h0] at hEq; cases hEq
      · rw [h0] at hId; cases hId
    simp only [hph1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, hSim⟩, hId⟩
    rw [hSim, hId]
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.deliverCoinR sender otId bit))) sim s1 track = track := by
      cases h0 : sim.simSender sender otId with
      | waitCoinR d idx => exact absurd h0 (hNotWCR d idx)
      | _ => simp [updateTrack, h0]
    rw [hTrEq]; exact hInv1

private theorem midInv_outer_party_sync_step {cap otCap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (nq : ComOTNetQ) (party sender : Fin 2) (otId : ℕ) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
      (.inr (.inr (.outer nq)))).run s)).support)
    (simBody : ComOTSimState → ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState))
    (postSync : ComOTSimState → ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState))
    (hSim : ∀ st : ComOTSimState, ((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run st =
      (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
        (if party ∈ C then pure (.ack, st) else simBody st))
    (hBody : ∀ st, simBody st = (simSyncOT C (otCap κ) sender otId st >>= postSync))
    (hCorEsc : ∀ sim track, party ∈ C →
      shouldEscape C (otCap κ) κ (.inr (.outer nq)) sim
        (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim track) = false ∧
      updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim track = track)
    (hHon : ∀ sim ideal track, GoodInv C cap otCap κ sim ideal track → party ∉ C →
      ∀ s1, ProbOracleComp.runWith (idealPureOracle C)
        (simSyncOT C (otCap κ) sender otId sim) ideal = PMF.pure (s1, ideal) →
      GoodInv C cap otCap κ s1 ideal track →
      s1.simHCom = sim.simHCom → s1.simFOT = sim.simFOT →
      (s1.simSender sender otId = sim.simSender sender otId ∨
        sim.simSender sender otId = .idle ∧ ∃ d, s1.simSender sender otId = .rotSend d 0) →
      (s1.simRecv sender otId = sim.simRecv sender otId ∨
        sim.simRecv sender otId = .idle ∧ ∃ d, s1.simRecv sender otId = .rotChoose d 0) →
      (s1.simSender sender otId ≠ .idle → otId < otCap κ) →
      (s1.simRecv sender otId ≠ .idle → otId < otCap κ) →
      (∀ ph, s1.simSender sender otId = ph → (∀ d, ph ≠ .rotSend d 0) →
        sim.simSender sender otId = ph) →
      (∀ ph, s1.simRecv sender otId = ph → (∀ d, ph ≠ .rotChoose d 0) →
        sim.simRecv sender otId = ph) →
      (∀ ph sim', s1.simSender sender otId = ph →
        (match ph with | .coinOpen _ _ | .waitDelta _ _ | .openAlign _ _ => False | _ => True) →
        updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId))) sim sim' track =
          track) →
      (∀ ph sim', s1.simRecv sender otId = ph →
        (match ph with | .coinSend _ _ | .auditStep _ _ | .stage1Delta _ _ | .stage2Z _ _
          | .stage6OpenD _ => False | _ => True) →
        updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId))) sim sim' track =
          track) →
      ∀ (rOut : ComOTNetR) (sim' : ComOTSimState) (ideal' : ComOTState),
      ((rOut, sim'), ideal') ∈
          (ProbOracleComp.runWith (idealPureOracle C) (postSync s1) ideal).support →
      shouldEscape C (otCap κ) κ (.inr (.outer nq)) sim
          (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim' track) = false →
      GoodInv C cap otCap κ sim' ideal'
        (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim' track)) :
    midInv cap otCap κ C y.2 := by
  refine midInv_outer_party_step nq party s hs y hy simBody hSim hCorEsc
    fun sim ideal track hInv hNC rOut sim' ideal' hx hEsc => ?_
  obtain ⟨s1, hs1Run, hInv1, hH1, hF1, _, _, hS1, hR1⟩ := runWith_simSyncOT_ext hInv sender otId
  rw [hBody, ProbOracleComp.runWith_bind, hs1Run, PMF.pure_bind] at hx
  exact hHon sim ideal track hInv hNC s1 hs1Run hInv1 hH1 hF1 hS1 hR1
    (fun hne => by_contra fun hge => hne (hInv1.outOfRangeIdle sender otId (by omega)).1)
    (fun hne => by_contra fun hge => hne (hInv1.outOfRangeIdle sender otId (by omega)).2.1)
    (fun ph h1 hne =>
      hS1.elim (fun hEq => hEq.symm.trans h1) fun ⟨_, d0, hRS⟩ => absurd (h1 ▸ hRS) (hne d0))
    (fun ph h1 hne =>
      hR1.elim (fun hEq => hEq.symm.trans h1) fun ⟨_, d0, hRC0⟩ => absurd (h1 ▸ hRC0) (hne d0))
    (fun ph s' h1 hNo => by
      rcases hS1 with hEq | ⟨hId, _⟩
      · cases ph <;> simp only [updateTrack, updateTrackSenderStep, ← hEq, h1,
          MidTrack.set_self_eq, ite_self] <;> exact False.elim hNo
      · simp [updateTrack, updateTrackSenderStep, hId, MidTrack.set_self_eq])
    (fun ph s' h1 hNo => by
      rcases hR1 with hEq | ⟨hId, _⟩
      · cases ph <;> simp only [updateTrack, updateTrackRecvStep, ← hEq, h1,
          MidTrack.set_self_eq, ite_self] <;> exact False.elim hNo
      · simp [updateTrack, updateTrackRecvStep, hId, MidTrack.set_self_eq])
    rOut sim' ideal' hx hEsc

end Cslib.Crypto.Protocols.UC
