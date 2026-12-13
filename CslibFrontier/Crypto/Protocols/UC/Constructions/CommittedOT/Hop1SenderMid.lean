/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderBase
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantFrame
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSenderBase
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSender
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Base
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Party
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderBase
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.UpdateSimp

/-!
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): Coin-Flip Sender Phases

This internal proof-support module proves exact `0`-error single-step `midKernel` intertwining
for `coinCommit` and `coinOpen`, plus shared multi-slot sender opening and tape-lens helpers
reused by alignment and derandomization steps.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Part 1: Shared Tape-Lens / `realSenderData` Helpers & Eager `coinCommit` -/

/-- The Stage-1 mask slot `uSlot c κ ot'` is disjoint from every in-range coin-commit slot
`cSSlot c κ otId j k`. -/
theorem uSlot_ne_cSSlot {c κ ot' otId j k : ℕ} (hplt : pairIdx κ j k < numPairs κ) :
    uSlot c κ ot' ≠ cSSlot c κ otId j k := by
  rw [show cSSlot c κ otId j k = otBase c κ otId + (4 * numPairs κ + pairIdx κ j k) by
    unfold cSSlot
    omega]
  exact uSlot_ne_of_lt_five c κ ot' otId _ (by omega)

/-- Updating `lensA s ot r₁ β₁` leaves `rawA` unchanged at any other `(r₂, β₂)` coordinate
(reused across `coinOpen`, `openAlign`, and `deliverD`). -/
private theorem rawA_lensA_ne {oc κ : ℕ} {sim : ComOTSimState} {s : Fin 2}
    {ot : Fin oc} {r₁ : Fin (numRots κ)} {r₂ : ℕ} {β₁ β₂ : Bool}
    (hne : r₂ ≠ r₁.val ∨ β₂ ≠ β₁) (v : Bool) (τ : FullTape oc κ) :
    rawA sim κ s ot.val (getSlotTape ((lensA s ot r₁ β₁).set τ v) s ot.val) r₂ β₂ =
      rawA sim κ s ot.val (getSlotTape τ s ot.val) r₂ β₂ := by
  unfold rawA
  cases sim.simABits s ot.val r₂ β₂ with
  | some _ => rfl
  | none =>
    split_ifs with hlt
    · simp only [lensA, getSlotTape, ot.isLt, ↓reduceDIte, updateSlotTape_self]
      exact update₂_of_ne _ r₁ ⟨r₂, hlt⟩ β₁ β₂ v
        (hne.imp (fun hr h => hr (congrArg Fin.val h)) id)
    · rfl

/-- Congruence for `realSenderData` from pointwise `effA`/`effCS` equalities (reused across
`coinOpen`, `openAlign`, and `deliverD`). -/
private theorem realSenderData_congr_eff {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim₁ sim₂ : ComOTSimState} {ideal : ComOTState}
    {tr₁ tr₂ : SlotTrack} {t₁ t₂ : SlotTape κ} {d₁ d₂ : SimSenderData} {rLim cLim : ℕ}
    (h0 : d₁.slot0 = d₂.slot0) (h1 : d₁.slot1 = d₂.slot1) (hOut : d₁.slotOut = d₂.slotOut)
    (hCR : d₁.cRBits = d₂.cRBits) (hDel : d₁.deltaBits = d₂.deltaBits)
    (hAl0 : d₁.align0 = d₂.align0) (hAl1 : d₁.align1 = d₂.align1)
    (hA : ∀ r b, r < rLim → effA C c κ sender otId sim₁ ideal tr₁ t₁ r b =
      effA C c κ sender otId sim₂ ideal tr₂ t₂ r b)
    (hCS : ∀ p, p < cLim → effCS κ tr₁ t₁ p = effCS κ tr₂ t₂ p) :
    realSenderData C c κ sender otId sim₁ ideal tr₁ t₁ d₁ rLim cLim =
      realSenderData C c κ sender otId sim₂ ideal tr₂ t₂ d₂ rLim cLim := by
  unfold realSenderData
  simp only [h0, h1, hOut, hCR, hDel, hAl0, hAl1]
  congr 1
  · exact funext fun r => by split_ifs with hr <;> [exact hA r false hr; rfl]
  · exact funext fun r => by split_ifs with hr <;> [exact hA r true hr; rfl]
  · exact funext fun p => by split_ifs with hp <;> [exact hCS p hp; rfl]

/-- Predicate capturing equality of all 10 receiver-side tracking fields of `SlotTrack` (reused
by `coinOpen`, `openAlign`, and `deliverD`). -/
private def SlotTrack.RecvSame (t₁ t₂ : SlotTrack) : Prop :=
  t₁.rCoinSent = t₂.rCoinSent ∧ t₁.rAudited = t₂.rAudited ∧ t₁.rAudSide = t₂.rAudSide ∧
  t₁.rAudB = t₂.rAudB ∧ t₁.rOpenedDelta = t₂.rOpenedDelta ∧ t₁.rDelta = t₂.rDelta ∧
  t₁.rAlign0 = t₂.rAlign0 ∧ t₁.rAlign1 = t₂.rAlign1 ∧ t₁.rOpenedD = t₂.rOpenedD ∧
  t₁.rDBit = t₂.rDBit

private theorem effA_congr_tapeA {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2} {otId : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {tr : SlotTrack} {t₁ t₂ : SlotTape κ}
    (hA : t₁.a = t₂.a) (rIdx : ℕ) (β : Bool) :
    effA C c κ sender otId sim ideal tr t₁ rIdx β =
      effA C c κ sender otId sim ideal tr t₂ rIdx β := by
  have hraw : ∀ r b, rawA sim κ sender otId t₁ r b = rawA sim κ sender otId t₂ r b :=
    fun r b => by
      unfold rawA
      rw [hA]
  have hbo : ∀ j br, blockOthers C κ sender otId sim tr t₁ j br =
      blockOthers C κ sender otId sim tr t₂ j br := fun j br =>
    xorRange_congr fun k _ => by split_ifs <;> [rfl; exact hraw _ _]
  have hb0 : ∀ br, block0Val C κ sender otId sim ideal tr t₁ br =
      block0Val C κ sender otId sim ideal tr t₂ br := fun br => by
    unfold block0Val
    dsimp only
    split_ifs
    · rfl
    · rw [hbo 0 br]
      congr 1
      cases pivOf C sender tr 0 with
      | none => rfl
      | some _ => exact hraw _ _
  unfold effA
  cases decodeRot κ rIdx with
  | mk j k side =>
    dsimp only
    by_cases h1 : (side == trSurv κ tr j k && pivOf C sender tr j == some k &&
        (if (1 - sender) ∈ C then (tr.sDelta (pairIdx κ j k) ^^ β) ==
          !((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId)).getD false else true)) =
            true
    · simp only [h1, ↓reduceIte]
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte]
        by_cases hE : tr.sOpenedE = true
        · simp only [hE, ↓reduceIte, hbo 0]
        · simp only [hE, Bool.false_eq_true, ↓reduceIte, hraw]
      · simp only [hj0, ↓reduceIte]
        by_cases hAl : j < tr.sOpenedAlign
        · simp only [hAl, ↓reduceIte, hb0, hbo]
        · simp only [hAl, ↓reduceIte, hraw]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, hraw]

private theorem realOf_lensCS_indep_coinCommit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (_hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .coinCommit d idx) (hidx : idx < numPairs κ)
    (v : Bool) (τ : FullTape (otCap κ) κ) :
    realOf C (cap κ) (otCap κ) κ sim ideal track
        ((lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ v) =
      realOf C (cap κ) (otCap κ) κ sim ideal track τ := by
  let τ' := (lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ v
  have hTapeNe : ∀ s' ot', ¬(s' = sender ∧ ot' = otId) →
      getSlotTape τ' s' ot' = getSlotTape τ s' ot' := fun s' ot' hne => by
    dsimp only [τ', lensCS]
    exact getSlotTape_update_of_ne τ (not_and_or.mp hne) _
  have hSameOther : ∀ s' ot',
      (getSlotTape τ' s' ot').a = (getSlotTape τ s' ot').a ∧
      (getSlotTape τ' s' ot').b = (getSlotTape τ s' ot').b ∧
      (getSlotTape τ' s' ot').u = (getSlotTape τ s' ot').u := fun s' ot' => by
    dsimp only [τ', lensCS]
    rw [getSlotTape_update_eq]
    split_ifs <;> simp
  have hA : ∀ s' ot' r b,
      effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r b :=
    fun s' ot' => effA_congr_tapeA (hSameOther s' ot').1
  have hU : ∀ s' ot', effU s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') =
      effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' => by
    simp only [effU, (hSameOther s' ot').2.2]
  have hB : ∀ s' ot' r, effB C κ s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') r =
      effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r := fun s' ot' r => by
    simp only [effB, hU, (hSameOther s' ot').2.1]
  have hYZ : ∀ s' ot',
      (∀ r, effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r) ∧
      effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' =>
    effYZ_congr (fun _ r b => hA s' ot' r b) (fun _ _ _ _ => rfl) (hB s' ot') (hU s' ot')
  have hCSNe : ∀ s' ot' p, (s' = sender → ot' = otId → p ≠ idx) →
      effCS κ (track s' ot') (getSlotTape τ' s' ot') p =
        effCS κ (track s' ot') (getSlotTape τ s' ot') p := by
    intro s' ot' p hne
    by_cases hso : s' = sender ∧ ot' = otId
    · rcases hso with ⟨rfl, rfl⟩
      unfold effCS
      split_ifs with h1 h2
      · rfl
      · simp only [τ', lensCS, getSlotTape, hot, ↓reduceDIte, updateSlotTape_self]
        exact Function.update_of_ne
          (show (⟨p, h2⟩ : Fin (numPairs κ)) ≠ ⟨idx, hidx⟩ from
            fun h => hne rfl rfl (congrArg Fin.val h)) _ _
      · rfl
    · rw [hTapeNe s' ot' hso]
  change realOf C (cap κ) (otCap κ) κ sim ideal track τ' = _
  refine realOf_eq_of_scratch_occ
    (fun s' ot' => by
      unfold realSenderPhase
      by_cases hs' : s' ∈ C
      · simp [hs']
      · simp only [hs', ↓reduceIte]
        by_cases hso : s' = sender ∧ ot' = otId
        · rcases hso with ⟨rfl, rfl⟩
          simp only [hph]
          congr 1
          exact realSenderData_congr_eff rfl rfl rfl rfl rfl rfl rfl
            (fun r b _ => hA s' ot' r b) (fun p hp => hCSNe s' ot' p fun _ _ => by omega)
        · rw [hTapeNe s' ot' hso])
    (fun s' ot' => by
      unfold realRecvPhase realRecvData effWire
      dsimp only
      simp only [hB, (hYZ s' ot').1, hU, (hYZ s' ot').2])
    (fun p hpC id hge hsB => by
      have hlt := (hInv.bankRel p).simBitsLt id hsB
      unfold effScratchBit effScratchOff
      dsimp only
      split_ifs with h1 h2 h3 h4 h5 h6
      · exact hA ..
      · refine hCSNe p (slotOTId (cap κ) κ id) _ fun hpEq hotEq hpeq => ?_
        subst hpEq
        have hOcc := (hInv.bankRel p).honestScratchBits hpC id hge hlt false (by
          simp only [scratchOcc, h1, h2, ↓reduceIte, hotEq, hph, senderCSLim, hpeq,
            lt_self_iff_false, decide_false])
        rw [hsB] at hOcc
        cases hOcc
      · exact hB ..
      · exact (hYZ ..).1 _
      · exact hU ..
      · exact congrFun (hYZ ..).2 _
      · unfold effWire
        rw [(hYZ ..).2])
    (fun dir sid => by
      unfold realFotEntry
      simp only [hA, hB])

private theorem midKernel_senderStep_coinCommit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .coinCommit d idx) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let s1 := sim.commitSlot sender (cSSlot (cap κ) κ otId j k) false
    let next :=
        if idx + 1 < numPairs κ then SimSenderPhase.coinCommit d (idx + 1) else .waitCoinR d 0
    let sim' := s1.setSender sender otId next
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
      ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track τ)) := by
  intro j k s1 next sim'
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hS0.idxBounds
  have hdec := decodePair_lt hidx
  have hPairEq : pairIdx κ j k = idx := pairIdx_decodePair κ idx
  have hC0 : (track sender otId).sOpenedCoin = 0 := by simpa [hph] using hS0.sOpenedCoinEq
  have hCSLt := cSSlot_lt (c := cap κ) (oc := otCap κ) hot hdec.1 hdec.2
  have hCSGe : ¬(cSSlot (cap κ) κ otId j k < cap κ) := by
    unfold cSSlot otBase
    omega
  have hCSNone : (sim.simHCom.hcom.bank sender).bits (cSSlot (cap κ) κ otId j k) = none := by
    have hOcc := honest_cSSlot_isSome hInv hs hot hdec.1 hdec.2 (by simp [hph])
    rw [hph, hPairEq] at hOcc
    simp only [senderCSLim, lt_self_iff_false, decide_false] at hOcc
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hOcc)
  have hSB_self : sim'.simHCom.hcom.bank sender =
      { sim.simHCom.hcom.bank sender with
        bits := Function.update (sim.simHCom.hcom.bank sender).bits
          (cSSlot (cap κ) κ otId j k) (some false) } := by
    simp [sim', s1, ComOTSimState.setSender, ComOTSimState.commitSlot, ComOTSimState.setBank]
  have hSB_ne : ∀ p, p ≠ sender → sim'.simHCom.hcom.bank p = sim.simHCom.hcom.bank p :=
    fun p hp => by
      simp [sim', s1, ComOTSimState.setSender, ComOTSimState.commitSlot, ComOTSimState.setBank,
        Function.update_of_ne hp]
  let L := lensCS (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨idx, hidx⟩
  have hPt : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      ((ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      (unifBool.eval.map fun cS =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track (L.set τ
            cS)))) := by
    intro τ real
    have hPh : real.hyb.senderPhase sender otId =
        .coinCommit (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) idx) idx := by
      simp [real, realOf, realSenderPhase, hs, hph]
    simp only [handleSenderStep, hPh, ProbOracleComp.runWith_sample_bind]
    simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hs, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext cS
    refine congrArg PMF.pure (congrArg (Prod.mk _) (congrArg (packReal cap otCap κ C) ?_))
    let τ' := L.set τ cS
    have hIndep : realOf C (cap κ) (otCap κ) κ sim ideal track τ' = real :=
      realOf_lensCS_indep_coinCommit hInv hs hot hph hidx cS τ
    have hEffCS : effCS κ (track sender otId) (getSlotTape τ' sender otId) idx = cS := by
      simp [effCS, hC0, hidx, τ', L, lensCS, getSlotTape, hot, updateSlotTape_self]
    have hA_sim' : ∀ s' ot' r b,
        effA C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r b =
          effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b :=
      fun s' ot' => effA_congr rfl (fun _ => by
        by_cases h1 : 1 - s' = sender
        · rw [h1, hSB_self]
          exact Function.update_of_ne (uSlot_ne_cSSlot (pairIdx_lt hdec.1 hdec.2)) _ _
        · rw [hSB_ne _ h1]) (fun _ _ => rfl) rfl
    have hCap' : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ').hcom.hcom.bank sender).cap =
        cap κ + otCap κ * comOTStride κ := by
      simp [realOf, realBank, hs, (hInv.bankRel sender).simCap]
    have hRCS' : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ').hcom.hcom.bank sender).bits
        (cSSlot (cap κ) κ otId j k) = none := by
      simp [realOf, realBank, hs, hCSGe, hCSNone]
    have hT : realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ' sender otId) d (numRots κ) idx =
        realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) idx := by
      have hP := congrFun (congrFun (congrArg (fun x => x.hyb.senderPhase) hIndep) sender) otId
      simpa [real, realOf, realSenderPhase, hs, hph] using hP
    have hDataEq : realSenderData C (cap κ) κ sender otId sim' ideal (track sender otId)
        (getSlotTape τ' sender otId) d (numRots κ) (idx + 1) =
        { realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) idx with
          cSBits := Function.update (realSenderData C (cap κ) κ sender otId sim ideal
            (track sender otId) (getSlotTape τ sender otId) d (numRots κ) idx).cSBits idx cS } := by
      rw [← hT]
      unfold realSenderData
      dsimp only
      congr 1
      · funext r
        split_ifs <;> [exact hA_sim' ..; rfl]
      · funext r
        split_ifs <;> [exact hA_sim' ..; rfl]
      · funext p
        by_cases hp : p = idx
        · subst hp
          simp [hEffCS]
        · rw [Function.update_of_ne hp]
          split_ifs <;> first | rfl | omega
    have hSc : effScratchBit C (cap κ) (otCap κ) κ sim' ideal track τ' sender
        (cSSlot (cap κ) κ otId j k) = cS := by
      rw [effScratchBit_cSSlot C (cap κ) (otCap κ) κ sim' ideal track τ' sender (otId := otId)
        hdec.1 hdec.2, hPairEq, hEffCS]
    rw [← hIndep]
    change _ = realOf C (cap κ) (otCap κ) κ sim' ideal track τ'
    dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, decodePair]
    simp only [show idx / privRep κ = j from rfl, show idx % privRep κ = k from rfl,
      hCap', hRCS', show cSSlot (cap κ) κ otId j k < cap κ + otCap κ * comOTStride κ from hCSLt,
      decide_true, Option.isNone_none, Bool.and_self, ↓reduceIte]
    rw [← hCap']
    refine realOf_sender_commit_step (sim := sim) (sim' := sim') (ideal := ideal) (track := track)
      hs rfl rfl rfl (fun s' ot' hne => setSender_ne s1 sender s' otId ot' next hne) hSB_ne
      (by simp [hSB_self]) (fun _ _ _ _ _ _ => rfl) hA_sim' ?_ ?_ ?_
    · simp only [realSenderPhase, hs, ↓reduceIte, sim', ComOTSimState.setSender,
        Function.update_self, next]
      by_cases hNext : idx + 1 < numPairs κ
      · simp only [hNext, ↓reduceIte]
        exact congrArg (fun x => SenderOTPhase.coinCommit x _) hDataEq.symm
      · have hEqN : idx + 1 = numPairs κ := by omega
        simp only [hNext, ↓reduceIte]
        exact congrArg (fun x => SenderOTPhase.waitCoinR x 0) (hEqN ▸ hDataEq.symm)
    · intro hScr
      funext id
      by_cases hEq : id = cSSlot (cap κ) κ otId j k
      · subst hEq
        simp [realBank, hs, hSB_self, hCSGe, hSc]
      · simp only [realOf, realBank, hs, ↓reduceIte, Function.update_of_ne hEq, hSB_self]
        by_cases hid : id < cap κ
        · simp [hid]
        · simp only [hid, ↓reduceIte, hScr sender id]
    · funext dir sid'
      simp only [realOf, realFotEntry, show sim'.simFOT = sim.simFOT from rfl, hA_sim']
  simp_rw [hPt]
  exact L.uniform_bind_eager fun τ =>
    ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track τ))

/-! ### Part 2: Shared Multi-Slot Sender Open Frame & Lazy `coinOpen` -/

private theorem ensureABit_uniform_eq {α : Type} {C : Finset (Fin 2)} {otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState}
    {sender : Fin 2} {otId rIdx : ℕ} (hot : otId < otCap κ) (hrIdx : rIdx < numRots κ)
    (β : Bool) (F : Bool → ComOTSimState → FullTape (otCap κ) κ → α)
    (hF : sim.simABits sender otId rIdx β = none → ∀ v τ,
      F v (sim.setABit sender otId rIdx β v) τ =
      F v sim ((lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v)) :
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map (fun τ =>
      F (rawA sim κ sender otId (getSlotTape τ sender otId) rIdx β) sim τ) =
    (ProbOracleComp.runWith (idealPureOracle C) (ensureABit sender otId rIdx β sim) ideal).bind
      fun ((v, s1), _) =>
        (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ => F v s1 τ := by
  unfold ensureABit
  cases hAB : sim.simABits sender otId rIdx β with
  | some v =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, rawA, hAB]
  | none =>
    simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, PMF.bind_bind,
      PMF.pure_bind]
    let L := lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β
    have hGet : ∀ τ, rawA sim κ sender otId (getSlotTape τ sender otId) rIdx β = L.get τ :=
      fun τ => by simp [rawA, hAB, hrIdx, L, lensA, getSlotTape, hot]
    simp_rw [hGet]
    rw [L.uniform_bind_of_set (fun v τ => F v sim τ)]
    congr 1
    funext v
    congr 1
    funext τ
    exact (hF hAB v τ).symm

/-- Chains `ensureABit_uniform_eq` through a monadic continuation `cont` on the RHS while
extracting `s1.simSender = sim.simSender` and `id1 = ideal` on support (called 3 times in
`coinOpen`). -/
private theorem ensureABit_bind_congr {α β_res : Type} {C : Finset (Fin 2)} {otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState}
    {sender : Fin 2} {otId rIdx : ℕ} (hot : otId < otCap κ) (hrIdx : rIdx < numRots κ)
    (β : Bool) (F : Bool → ComOTSimState → FullTape (otCap κ) κ → α)
    (cont : Bool × ComOTSimState → ProbOracleComp FComOTRoutedSpec β_res)
    (G : β_res × ComOTState → PMF α)
    (hF : sim.simABits sender otId rIdx β = none → ∀ v τ,
      F v (sim.setABit sender otId rIdx β v) τ =
      F v sim ((lensA sender ⟨otId, hot⟩ ⟨rIdx, hrIdx⟩ β).set τ v))
    (hCont : ∀ v s1, s1.simSender = sim.simSender →
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map (fun τ => F v s1 τ) =
        (ProbOracleComp.runWith (idealPureOracle C) (cont (v, s1)) ideal).bind G) :
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map (fun τ =>
      F (rawA sim κ sender otId (getSlotTape τ sender otId) rIdx β) sim τ) =
    (ProbOracleComp.runWith (idealPureOracle C)
        (ensureABit sender otId rIdx β sim >>= cont) ideal).bind G := by
  rw [ensureABit_uniform_eq hot hrIdx β F hF, ProbOracleComp.runWith_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨v, s1⟩, id1⟩ h1 => ?_
  obtain ⟨rfl, _, _, hS, _⟩ := runWith_ensureABit h1
  exact hCont v s1 hS

private theorem openSlots_props (sender : Fin 2) (c : ℕ) (ops : List (List ℕ × Bool))
    (hNU : ∀ p ∈ ops, p.1.all (· < c) = false) (sim : ComOTSimState) :
    let sOps := ops.foldl (fun s p => s.openSlot sender p.1 p.2) sim
    sOps.simFOT = sim.simFOT ∧ sOps.simSentCoinR = sim.simSentCoinR ∧
    sOps.simSender = sim.simSender ∧ sOps.simRecv = sim.simRecv ∧
    sOps.simABits = sim.simABits ∧ sOps.simHCom.andSlots = sim.simHCom.andSlots ∧
    (∀ q ≠ sender, sOps.simHCom.hcom.bank q = sim.simHCom.hcom.bank q) ∧
    sOps.simHCom.hcom.bank sender =
      { sim.simHCom.hcom.bank sender with
        opened := ops.foldl (fun op p => Function.update op p.1 (some p.2))
          (sim.simHCom.hcom.bank sender).opened } ∧
    (∀ l, l.all (· < c) = true →
      (sOps.simHCom.hcom.bank sender).opened l = (sim.simHCom.hcom.bank sender).opened l) := by
  induction ops generalizing sim with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  | cons p rest ih =>
    have hp := hNU p (List.mem_cons_self ..)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      ih (fun q hq => hNU q (List.mem_cons_of_mem _ hq)) (sim.openSlot sender p.1 p.2)
    have hSelf : (sim.openSlot sender p.1 p.2).simHCom.hcom.bank sender =
        { sim.simHCom.hcom.bank sender with
          opened := Function.update (sim.simHCom.hcom.bank sender).opened p.1 (some p.2) } := by
      simp [ComOTSimState.openSlot, ComOTSimState.setBank]
    have hNe : ∀ q ≠ sender,
        (sim.openSlot sender p.1 p.2).simHCom.hcom.bank q = sim.simHCom.hcom.bank q :=
      fun q hq => by simp [ComOTSimState.openSlot, ComOTSimState.setBank, Function.update_of_ne hq]
    refine ⟨h1, h2, h3, h4, h5, h6, fun q hq => (h7 q hq).trans (hNe q hq), ?_, fun l hl => ?_⟩
    · simp only [List.foldl_cons, h8, hSelf]
    · rw [List.foldl_cons, h9 l hl, hSelf]
      exact Function.update_of_ne (fun h => by subst h; simp [hl] at hp) _ _

private theorem ite_all_foldl_update {c : ℕ} (ops : List (List ℕ × Bool))
    (hNU : ∀ p ∈ ops, p.1.all (· < c) = false) (f g : List ℕ → Option Bool) :
    (fun l => if l.all (· < c) then f l
      else ops.foldl (fun (op : List ℕ → Option Bool) p => Function.update op p.1 (some p.2)) g l) =
      ops.foldl (fun (op : List ℕ → Option Bool) p => Function.update op p.1 (some p.2))
        (fun l => if l.all (· < c) then f l else g l) := by
  induction ops generalizing g with
  | nil => rfl
  | cons p rest ih =>
    have hp := hNU p (List.mem_cons_self ..)
    rw [List.foldl_cons, List.foldl_cons, ih (fun q hq => hNU q (List.mem_cons_of_mem _ hq))]
    congr 1
    funext l
    by_cases hlp : l = p.1
    · subst hlp
      simp [hp]
    · simp [Function.update_of_ne hlp]

/-- Multi-slot sender opening frame lemma (shared by `coinOpen`, `openAlign`, and `deliverD`):
folding `openSlot` over non-user lists `ops` followed by `setSender` updates ONLY
`hyb.senderPhase sender otId` and `hcom.hcom.bank sender.opened` in `realOf`. -/
private theorem realOf_sender_openSlots_step {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal ideal' : ComOTState} {track track' : MidTrack}
    {sender : Fin 2} (hs : sender ∉ C) {otId : ℕ}
    (ops : List (List ℕ × Bool)) (next : SimSenderPhase)
    (hNU : ∀ p ∈ ops, p.1.all (· < cap κ) = false)
    (hIdHCom : ideal'.hcomAnd = ideal.hcomAnd)
    (hIdOT : ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub ∧
      (ideal'.otSlots s ot).recvSub = (ideal.otSlots s ot).recvSub ∧
      (ideal'.otSlots s ot).outputBit = (ideal.otSlots s ot).outputBit)
    (hTrNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → track' s ot = track s ot)
    (hTrRecv : (track' sender otId).RecvSame (track sender otId))
    (τ₁ τ₂ : FullTape (otCap κ) κ)
    (hEffA_self : ∀ r b,
      effA C (cap κ) κ sender otId
          ((ops.foldl (fun s p => s.openSlot sender p.1 p.2) sim).setSender sender otId next)
          ideal' (track' sender otId) (getSlotTape τ₁ sender otId) r b =
        effA C (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ₂ sender otId) r b)
    (hEffCS_self : ∀ pIdx,
      effCS κ (track' sender otId) (getSlotTape τ₁ sender otId) pIdx =
        effCS κ (track sender otId) (getSlotTape τ₂ sender otId) pIdx)
    (hTapeNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → getSlotTape τ₁ s ot = getSlotTape τ₂ s ot)
    (hOtherSelf : (getSlotTape τ₁ sender otId).b = (getSlotTape τ₂ sender otId).b ∧
      (getSlotTape τ₁ sender otId).u = (getSlotTape τ₂ sender otId).u) :
    let sOps := ops.foldl (fun s p => s.openSlot sender p.1 p.2) sim
    let sim' := sOps.setSender sender otId next
    let real₂ := realOf C (cap κ) (otCap κ) κ sim ideal track τ₂
    let newPh := realSenderPhase C (cap κ) κ sender otId sim' ideal'
      (track' sender otId) (getSlotTape τ₁ sender otId)
    let newOp := ops.foldl (fun (op : List ℕ → Option Bool) p => Function.update op p.1 (some p.2))
      (real₂.hcom.hcom.bank sender).opened
    let newBank := { real₂.hcom.hcom.bank sender with opened := newOp }
    realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ₁ =
      { real₂ with
        hyb := real₂.hyb.setSender sender otId newPh
        hcom := { real₂.hcom with
          hcom := { bank := Function.update real₂.hcom.hcom.bank sender newBank } } } := by
  intro sOps sim' real₂ newPh newOp newBank
  obtain ⟨hFOT, hCR, hS, hR, hAB, hAnd, hBNe, hBSelf, hOpenUser⟩ :=
    openSlots_props sender (cap κ) ops hNU sim
  have hEffA : ∀ s' ot' r b,
      effA C (cap κ) κ s' ot' sim' ideal' (track' s' ot') (getSlotTape τ₁ s' ot') r b =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot') r b := by
    intro s' ot' r b
    by_cases hEq : s' = sender ∧ ot' = otId
    · rcases hEq with ⟨rfl, rfl⟩
      exact hEffA_self r b
    · have hne := not_and_or.mp hEq
      rw [hTrNe s' ot' hne, hTapeNe s' ot' hne]
      exact effA_congr (sim₁ := sim') (sim₂ := sim) (congrFun (congrFun hAB s') ot') (fun _ => by
        by_cases h1 : 1 - s' = sender
        · rw [h1]
          exact congrFun (congrArg HComState.bits hBSelf) _
        · exact congrFun (congrArg HComState.bits (hBNe _ h1)) _)
        (fun _ _ => by simp only [targetE, hIdHCom, (hIdOT s' ot').1]) rfl r b
  have hEffCS : ∀ s' ot' pIdx,
      effCS κ (track' s' ot') (getSlotTape τ₁ s' ot') pIdx =
        effCS κ (track s' ot') (getSlotTape τ₂ s' ot') pIdx := by
    intro s' ot' pIdx
    by_cases hEq : s' = sender ∧ ot' = otId
    · rcases hEq with ⟨rfl, rfl⟩
      exact hEffCS_self pIdx
    · have hne := not_and_or.mp hEq
      rw [hTrNe s' ot' hne, hTapeNe s' ot' hne]
  have hOther : ∀ s' ot',
      (getSlotTape τ₁ s' ot').b = (getSlotTape τ₂ s' ot').b ∧
      (getSlotTape τ₁ s' ot').u = (getSlotTape τ₂ s' ot').u := fun s' ot' => by
    by_cases hEq : s' = sender ∧ ot' = otId
    · rcases hEq with ⟨rfl, rfl⟩
      exact hOtherSelf
    · rw [hTapeNe s' ot' (not_and_or.mp hEq)]
      exact ⟨rfl, rfl⟩
  have hBase := realOf_sender_open_phase (sim := sim) (sim' := sim') (ideal := ideal)
    (ideal' := ideal') (track := track) (track' := track') hs hFOT hCR
    (fun s' ot' hne => (setSender_ne sOps sender s' otId ot' next hne).trans
      (congrFun (congrFun hS s') ot')) hR hBNe
    (by
      change sOps.simHCom.hcom.bank sender = _
      simp only [sim', ComOTSimState.setSender, sOps, hBSelf])
    hAnd hIdHCom hIdOT hTrNe hTrRecv hOpenUser τ₁ τ₂ hEffA hEffCS hOther
  rw [hBase]
  have hOpEq : (fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank sender).opened l
      else (sim'.simHCom.hcom.bank sender).opened l) = newOp := by
    dsimp only [newOp, real₂, realOf]
    unfold realBank
    simp only [hs, ↓reduceIte, sim', ComOTSimState.setSender, sOps, hBSelf]
    exact ite_all_foldl_update ops hNU _ _
  rw [hOpEq]

private theorem realOf_openCS_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} {otId idx : ℕ} (hot : otId < otCap κ) (hidx : idx < numPairs κ)
    (hC : (track sender otId).sOpenedCoin = idx) (hAl : (track sender otId).sOpenedAlign = 1)
    (hE : (track sender otId).sOpenedE = false) (cS : Bool) (τ : FullTape (otCap κ) κ) :
    realOf C (cap κ) (otCap κ) κ sim ideal
        (track.set sender otId { track sender otId with
          sOpenedCoin := idx + 1, sCS := Function.update (track sender otId).sCS idx cS }) τ =
      realOf C (cap κ) (otCap κ) κ sim ideal track
        ((lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ cS) := by
  let tr1 : SlotTrack := { track sender otId with
    sOpenedCoin := idx + 1, sCS := Function.update (track sender otId).sCS idx cS }
  change realOf C (cap κ) (otCap κ) κ sim ideal (track.set sender otId tr1) τ = _
  let τ' := (lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ cS
  have hSameOther : ∀ s' ot',
      (getSlotTape τ' s' ot').a = (getSlotTape τ s' ot').a ∧
      (getSlotTape τ' s' ot').b = (getSlotTape τ s' ot').b ∧
      (getSlotTape τ' s' ot').u = (getSlotTape τ s' ot').u := fun s' ot' => by
    dsimp only [τ', lensCS]
    rw [getSlotTape_update_eq]
    split_ifs <;> simp
  have hCS : ∀ s' ot' p,
      effCS κ ((track.set sender otId tr1) s' ot') (getSlotTape τ s' ot') p =
        effCS κ (track s' ot') (getSlotTape τ' s' ot') p := fun s' ot' p => by
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩
      simp only [MidTrack.set, Function.update_self]
      unfold effCS
      by_cases hlt : p < idx
      · simp [tr1, hC, hlt, show p < idx + 1 by omega, Function.update_of_ne (by omega : p ≠ idx)]
      · by_cases heq : p = idx
        · subst heq
          simp [tr1, hC, hidx, τ', lensCS, getSlotTape, hot, updateSlotTape_self]
        · simp only [tr1, hC, hlt, show ¬(p < idx + 1) by omega, ↓reduceIte]
          split_ifs with hp
          · simp only [τ', lensCS, getSlotTape, hot, ↓reduceDIte, updateSlotTape_self]
            exact (Function.update_of_ne
              (show (⟨p, hp⟩ : Fin (numPairs κ)) ≠ ⟨idx, hidx⟩ from
                fun h => heq (congrArg Fin.val h)) _ _).symm
          · rfl
    · rw [MidTrack.set_ne track sender s' otId ot' tr1 (not_and_or.mp h)]
      dsimp only [τ', lensCS]
      rw [getSlotTape_update_of_ne τ (not_and_or.mp h)]
  have hA : ∀ s' ot' r b,
      effA C (cap κ) κ s' ot' sim ideal ((track.set sender otId tr1) s' ot') (getSlotTape τ s' ot')
        r b =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b :=
    fun s' ot' r b => by
      by_cases h : s' = sender ∧ ot' = otId
      · rcases h with ⟨rfl, rfl⟩
        simp only [MidTrack.set, Function.update_self]
        rw [effA_eq_rawA_of_before_align (by simp [tr1, hAl]) (by simp [tr1, hE]),
          effA_eq_rawA_of_before_align (by omega) hE]
        unfold rawA
        rw [(hSameOther s' ot').1]
      · rw [MidTrack.set_ne track sender s' otId ot' tr1 (not_and_or.mp h)]
        exact effA_congr_tapeA (hSameOther s' ot').1.symm r b
  have hU : ∀ s' ot',
      effU s' ot' ideal ((track.set sender otId tr1) s' ot') (getSlotTape τ s' ot') =
        effU s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') := fun s' ot' => by
    unfold effU
    rw [(hSameOther s' ot').2.2]
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩
      simp [MidTrack.set, tr1]
    · rw [MidTrack.set_ne track sender s' otId ot' tr1 (not_and_or.mp h)]
  have hB : ∀ s' ot' r,
      effB C κ s' ot' ideal ((track.set sender otId tr1) s' ot') (getSlotTape τ s' ot') r =
        effB C κ s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') r := fun s' ot' r => by
    unfold effB
    dsimp only
    rw [hU, (hSameOther s' ot').2.1]
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩
      simp [MidTrack.set, tr1]
    · rw [MidTrack.set_ne track sender s' otId ot' tr1 (not_and_or.mp h)]
  have hY : ∀ s' ot' r,
      effY C (cap κ) κ s' ot' sim ideal ((track.set sender otId tr1) s' ot') (getSlotTape τ s' ot')
        r =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r :=
    fun s' ot' r => by
      unfold effY
      dsimp only
      rw [hB]
      split_ifs <;> [rfl; exact hA ..]
  have hZ : ∀ s' ot',
      effZ C (cap κ) κ s' ot' sim ideal ((track.set sender otId tr1) s' ot')
          (getSlotTape τ s' ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') := fun s' ot' =>
    funext fun j => by
      unfold effZ effBlockY
      dsimp only
      by_cases hj : j < majWidth κ
      · simp only [hj, ↓reduceIte]
        rw [xorRange_congr fun k _ => hY s' ot' _, hU]
        by_cases h : s' = sender ∧ ot' = otId
        · rcases h with ⟨rfl, rfl⟩
          simp [MidTrack.set, tr1]
        · rw [MidTrack.set_ne track sender s' otId ot' tr1 (not_and_or.mp h)]
      · simp only [hj, ↓reduceIte]
  change _ = realOf C (cap κ) (otCap κ) κ sim ideal track τ'
  exact realOf_eq_of_scratch_occ
    (fun s' ot' => by
      unfold realSenderPhase realSenderData
      dsimp only
      simp only [hA, hCS])
    (fun s' ot' => by
      unfold realRecvPhase realRecvData effWire
      dsimp only
      simp only [hB, hY, hU, hZ])
    (fun p _ id _ _ => effScratchBit_eq_of_parts hA hCS hB hY hU hZ p id)
    (fun dir sid => by
      unfold realFotEntry
      simp only [hA, hB])

private theorem midKernel_senderStep_coinOpen {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .coinOpen d idx) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let r := 1 - sender
    let rBank := sim.simHCom.hcom.bank r
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let cS ← ProbOracleComp.sample unifBool
      let cBit := cS ^^ d.cRBits idx
      let audIdx := rotIdx κ j k cBit
      let (a0, s1) ← ensureABit sender otId audIdx false sim
      let (a1, s2) ← ensureABit sender otId audIdx true s1
      let s3 ← if r ∈ C then
          (do
            let survIdx := rotIdx κ j k (!cBit)
            let bSurv := (rBank.bits (bSlot (cap κ) κ otId j k (!cBit))).getD false
            let (_, s') ← ensureABit sender otId survIdx bSurv s2
            pure s')
        else pure s2
      let s4 := ((s3.openSlot sender [cSSlot (cap κ) κ otId j k] cS).openSlot
        sender [a0Slot (cap κ) κ otId j k cBit] a0).openSlot sender [a1Slot (cap κ) κ otId j k cBit]
          a1
      let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
      let next := if idx + 1 < numPairs κ then .coinOpen d' (idx + 1) else .auditVerify d' 0
      return (.ack, s4.setSender sender otId next)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, sim'), ideal') =>
      let track' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim sim' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ)) := by
  intro j k r rBank simComp
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hS0.idxBounds
  have hdec := decodePair_lt hidx
  have hPairEq : pairIdx κ j k = idx := pairIdx_decodePair κ idx
  have hC0 : (track sender otId).sOpenedCoin = idx := by simpa [hph] using hS0.sOpenedCoinEq
  have hAl1 : (track sender otId).sOpenedAlign = 1 := by simpa [hph] using hS0.sOpenedAlignEq
  have hEF : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hCSOcc : ((sim.simHCom.hcom.bank sender).bits (cSSlot (cap κ) κ otId j k)).isSome = true :=
    by simpa [hph, hPairEq, senderCSLim, hidx] using
      honest_cSSlot_isSome hInv hs hot (j := j) (k := k) hdec.1 hdec.2 (by simp [hph])
  have hAOcc (side β : Bool) :
      ((sim.simHCom.hcom.bank sender).bits (aSlot (cap κ) κ otId j k side β)).isSome = true := by
    simpa [hph, senderRotLim, rotIdx_lt (j := j) (k := k) hdec.1 hdec.2 side] using
      honest_aSlot_isSome hInv hs hot (j := j) (k := k) hdec.1 hdec.2 (by simp [hph]) side β
  let opsOf (cS a0 a1 : Bool) : List (List ℕ × Bool) :=
    [([cSSlot (cap κ) κ otId j k], cS), ([a0Slot (cap κ) κ otId j k (cS ^^ d.cRBits idx)], a0),
      ([a1Slot (cap κ) κ otId j k (cS ^^ d.cRBits idx)], a1)]
  let stepReal (cS a0 a1 : Bool) (real : RealFlatState) : RealFlatState :=
    let b0 := real.hcom.hcom.bank sender
    let b1 := { b0 with
      opened := (opsOf cS a0 a1).foldl (fun op p => Function.update op p.1 (some p.2)) b0.opened }
    { real with
      hyb := real.hyb.setSender sender otId (match real.hyb.senderPhase sender otId with
        | .coinOpen rd _ =>
          if idx + 1 < numPairs κ then SenderOTPhase.coinOpen rd (idx + 1) else .auditVerify rd 0
        | ph => ph)
      hcom := { real.hcom with hcom := { bank := Function.update real.hcom.hcom.bank sender b1 } } }
  let LcS := lensCS (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨idx, hidx⟩
  let fReal (cS : Bool) (τ : FullTape (otCap κ) κ) :=
    ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR), packReal cap otCap κ C (stepReal cS
      (rawA sim κ sender otId (getSlotTape τ sender otId) (rotIdx κ j k (cS ^^ d.cRBits idx)) false)
      (rawA sim κ sender otId (getSlotTape τ sender otId) (rotIdx κ j k (cS ^^ d.cRBits idx)) true)
      (realOf C (cap κ) (otCap κ) κ sim ideal track τ)))
  have hRealPt : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C) (handleSenderStep (cap κ) κ sender otId real.hyb)
        (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
          ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      PMF.pure (fReal (LcS.get τ) τ) := by
    intro τ real
    let cS := LcS.get τ
    have hPh : real.hyb.senderPhase sender otId = .coinOpen (realSenderData C (cap κ) κ sender otId
        sim ideal (track sender otId) (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) idx :=
      by simp [real, realOf, realSenderPhase, hs, hph]
    have hcSBit : (real.hcom.hcom.bank sender).bits (cSSlot (cap κ) κ otId j k) = some cS := by
      have hSc := effScratchBit_cSSlot C (cap κ) (otCap κ) κ sim ideal track τ sender
        (otId := otId) (j := j) (k := k) hdec.1 hdec.2
      rw [hPairEq] at hSc
      simp only [real, realOf, realBank, hs, ↓reduceIte,
        Nat.not_lt.mpr (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))),
        hCSOcc, hSc]
      simp [effCS, hC0, hidx, cS, LcS, lensCS, getSlotTape, hot]
    have haBit (β : Bool) : (real.hcom.hcom.bank sender).bits
        (aSlot (cap κ) κ otId j k (cS ^^ d.cRBits idx) β) = some (rawA sim κ sender otId
          (getSlotTape τ sender otId) (rotIdx κ j k (cS ^^ d.cRBits idx)) β) := by
      have hSc := effScratchBit_aSlot C (cap κ) (otCap κ) κ sim ideal track τ sender
        (otId := otId) (j := j) (k := k) hdec.1 hdec.2 (cS ^^ d.cRBits idx) β
      simp only [real, realOf, realBank, hs, ↓reduceIte,
        show ¬(aSlot (cap κ) κ otId j k (cS ^^ d.cRBits idx) β < cap κ) by
          cases β <;> simp [aSlot, a0Slot, a1Slot, otBase] <;> omega, hAOcc, hSc]
      rw [effA_eq_rawA_of_before_align (by omega) hEF]
    simp only [handleSenderStep, hPh, show (realSenderData C (cap κ) κ sender otId sim ideal
        (track sender otId) (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)).cSBits idx =
        cS by simp [realSenderData, hidx, effCS, hC0, cS, LcS, lensCS, getSlotTape, hot],
      show idx / privRep κ = j from rfl, show idx % privRep κ = k from rfl, show (realSenderData C
        (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) d
        (numRots κ) (numPairs κ)).cRBits idx = d.cRBits idx from rfl, ProbOracleComp.runWith_bind,
      realSubOracle_qHCom hs, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    congr 2
    dsimp only [fReal, stepReal, opsOf, List.foldl_cons, List.foldl_nil, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, HComState.allCommitted, xorBits]
    dsimp only [real] at hPh hcSBit haBit ⊢
    simp only [hPh, Function.update_self, hcSBit, by simpa [aSlot] using haBit false,
      by simpa [aSlot] using haBit true, List.all_cons, List.all_nil, Option.isSome_some,
      Bool.and_self, ↓reduceIte, Option.getD_some, Bool.false_xor, Function.update_idem]
    rfl
  simp_rw [hRealPt]
  change (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map (fun τ => fReal (LcS.get τ) τ) = _
  rw [LcS.uniform_bind_of_set fReal]
  dsimp only [simComp]
  rw [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
  congr 1
  funext cS
  dsimp only [fReal, LcS]
  let cBit := cS ^^ d.cRBits idx
  let audIdx := rotIdx κ j k cBit
  let survIdx := rotIdx κ j k (!cBit)
  have haudLt : audIdx < numRots κ := rotIdx_lt hdec.1 hdec.2 cBit
  have hsurvLt : survIdx < numRots κ := rotIdx_lt hdec.1 hdec.2 (!cBit)
  let tr1 : SlotTrack := { track sender otId with
    sOpenedCoin := idx + 1, sCS := Function.update (track sender otId).sCS idx cS }
  let track1 := track.set sender otId tr1
  let mkOut (s : RealFlatState) :=
    ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR), packReal cap otCap κ C s)
  have hRawCS (β : Bool) (τ : FullTape (otCap κ) κ) :
      rawA sim κ sender otId (getSlotTape ((lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ cS)
        sender otId) (rotIdx κ j k (cS ^^ d.cRBits idx)) β =
      rawA sim κ sender otId (getSlotTape τ sender otId) (rotIdx κ j k (cS ^^ d.cRBits idx)) β := by
    cases h : sim.simABits sender otId (rotIdx κ j k (cS ^^ d.cRBits idx)) β with
    | some _ => simp [rawA, h]
    | none => simp [rawA, h, lensCS, getSlotTape, hot, updateSlotTape_self]
  simp_rw [hRawCS false, hRawCS true, ← realOf_openCS_eq hot hidx hC0 hAl1 hEF cS]
  refine ensureABit_bind_congr hot haudLt false
    (fun a0 s τ => mkOut (stepReal cS a0
      (rawA s κ sender otId (getSlotTape τ sender otId) audIdx true)
      (realOf C (cap κ) (otCap κ) κ s ideal track1 τ))) _ _
    (fun hnone v τ => by
      rw [show rawA (sim.setABit sender otId audIdx false v) κ sender otId
          (getSlotTape τ sender otId) audIdx true =
          rawA sim κ sender otId (getSlotTape τ sender otId) audIdx true by
          simp only [rawA, setABit_ne sim sender sender otId otId audIdx audIdx false true v
            (Or.inr (Or.inr (Or.inr Bool.false_ne_true.symm)))],
        ← rawA_lensA_ne (ot := ⟨otId, hot⟩) (r₁ := ⟨audIdx, haudLt⟩)
          (Or.inr Bool.false_ne_true.symm) v τ,
        realOf_setABit_eq hot haudLt hnone]) fun a0 s1 h1S => ?_
  refine ensureABit_bind_congr hot haudLt true
    (fun a1 s τ => mkOut (stepReal cS a0 a1 (realOf C (cap κ) (otCap κ) κ s ideal track1 τ))) _ _
    (fun hnone v τ => by rw [realOf_setABit_eq hot haudLt hnone]) fun a1 s2 h2S => ?_
  let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
  let next :=
    if idx + 1 < numPairs κ then SimSenderPhase.coinOpen d' (idx + 1) else .auditVerify d' 0
  let mkSim' (s3 : ComOTSimState) :=
    ((opsOf cS a0 a1).foldl (fun s p => s.openSlot sender p.1 p.2) s3).setSender sender otId next
  suffices hPt : ∀ s3 : ComOTSimState, s3.simSender = sim.simSender → ∀ τ,
      stepReal cS a0 a1 (realOf C (cap κ) (otCap κ) κ s3 ideal track1 τ) =
        realOf C (cap κ) (otCap κ) κ (mkSim' s3) ideal
          (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
            sim (mkSim' s3) track) τ by
    by_cases hrC : r ∈ C
    · simp only [hrC, ↓reduceIte, bind_assoc]
      exact ensureABit_bind_congr hot hsurvLt
        ((rBank.bits (bSlot (cap κ) κ otId j k (!cBit))).getD false)
        (fun _ s τ => mkOut (stepReal cS a0 a1 (realOf C (cap κ) (otCap κ) κ s ideal track1 τ)))
        _ _ (fun hnone v τ => by rw [realOf_setABit_eq hot hsurvLt hnone])
        fun _ s3 h3S => by
          simp only [pure_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
          exact congrArg (PMF.map · _)
            (funext fun τ => congrArg mkOut (hPt s3 (h3S.trans (h2S.trans h1S)) τ))
    · simp only [hrC, ↓reduceIte, pure_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
      exact congrArg (PMF.map · _) (funext fun τ => congrArg mkOut (hPt s2 (h2S.trans h1S) τ))
  intro s3 h3S τ
  let track' := updateTrack C (cap κ) (otCap κ) κ
    (.inr (.outer (.senderStep sender otId))) sim (mkSim' s3) track
  have hCSOp : ((mkSim' s3).simHCom.hcom.bank sender).opened [cSSlot (cap κ) κ otId j k] =
      some cS := by
    have hlt : rotIdx κ j k (cS ^^ d.cRBits idx) < 2 * numPairs κ := by simpa [numRots] using haudLt
    have hne1 : [cSSlot (cap κ) κ otId j k] ≠ [a1Slot (cap κ) κ otId j k (cS ^^ d.cRBits idx)] := by
      simp only [ne_eq, List.cons.injEq, and_true, cSSlot, a1Slot]
      omega
    have hne0 : [cSSlot (cap κ) κ otId j k] ≠ [a0Slot (cap κ) κ otId j k (cS ^^ d.cRBits idx)] := by
      simp only [ne_eq, List.cons.injEq, and_true, cSSlot, a0Slot]
      omega
    simp only [mkSim', opsOf, List.foldl_cons, List.foldl_nil, ComOTSimState.setSender,
      ComOTSimState.openSlot, ComOTSimState.setBank, Function.update_self]
    update_simp
  have hTrSelf : ((track' sender otId).sCS = tr1.sCS ∧
      (track' sender otId).sOpenedCoin = tr1.sOpenedCoin ∧
      (track' sender otId).sOpenedAlign = 1 ∧ (track' sender otId).sOpenedE = false) ∧
      (track' sender otId).RecvSame (track1 sender otId) := by
    simp only [track', track1, updateTrack, hs, not_false_eq_true, hot, and_self, ↓reduceIte,
      MidTrack.set, Function.update_self, updateTrackSenderStep, hph, SlotTrack.RecvSame,
      show idx / privRep κ = j from rfl, show idx % privRep κ = k from rfl,
      hCSOp, Option.getD_some, tr1]
    split_ifs <;> exact ⟨⟨rfl, rfl, hAl1, hEF⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEffA_self (r' : ℕ) (b' : Bool) : effA C (cap κ) κ sender otId (mkSim' s3) ideal
      (track' sender otId) (getSlotTape τ sender otId) r' b' = effA C (cap κ) κ sender otId s3
        ideal (track1 sender otId) (getSlotTape τ sender otId) r' b' := by
    rw [effA_eq_rawA_of_before_align (by omega) hTrSelf.1.2.2.2,
      effA_eq_rawA_of_before_align (by simp [track1, MidTrack.set, tr1, hAl1])
        (by simp [track1, MidTrack.set, tr1, hEF])]
    rfl
  have hEffCS_self (pIdx : ℕ) : effCS κ (track' sender otId) (getSlotTape τ sender otId) pIdx =
      effCS κ (track1 sender otId) (getSlotTape τ sender otId) pIdx := by
    simp only [effCS, track1, MidTrack.set, Function.update_self, hTrSelf.1.1, hTrSelf.1.2.1]
  rw [realOf_sender_openSlots_step (sim := s3) (ideal := ideal) (ideal' := ideal)
    (track := track1) (track' := track') hs (opsOf cS a0 a1) next (by
      simp [opsOf, cSSlot, a0Slot, a1Slot, otBase]
      omega) rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun s' ot' hne => by
      simp only [track', track1, updateTrack, hs, not_false_eq_true, hot, and_self, ↓reduceIte]
      rw [MidTrack.set_ne track sender s' otId ot' _ hne,
        MidTrack.set_ne track sender s' otId ot' _ hne])
    hTrSelf.2 τ τ hEffA_self hEffCS_self (fun _ _ _ => rfl) ⟨rfl, rfl⟩]
  dsimp only [stepReal]
  rw [show (realOf C (cap κ) (otCap κ) κ s3 ideal track1 τ).hyb.senderPhase sender otId =
      .coinOpen (realSenderData C (cap κ) κ sender otId s3 ideal (track1 sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) idx by
      simp [realOf, realSenderPhase, hs, h3S, hph]]
  have hDataEq := realSenderData_congr_eff (sim₁ := mkSim' s3) (sim₂ := s3) (d₁ := d') (d₂ := d)
    (rLim := numRots κ) (cLim := numPairs κ) rfl rfl rfl rfl rfl rfl rfl
    (fun r' b' _ => hEffA_self r' b') (fun p' _ => hEffCS_self p')
  simp only [realSenderPhase, hs, ↓reduceIte,
    show ((opsOf cS a0 a1).foldl (fun s p => s.openSlot sender p.1 p.2) s3).setSender sender otId
      next = mkSim' s3 from rfl,
    show (mkSim' s3).simSender sender otId = next by simp [mkSim', ComOTSimState.setSender]]
  dsimp only [next]
  by_cases hNext : idx + 1 < numPairs κ <;> simp only [hNext, ↓reduceIte, hDataEq]

end Cslib.Crypto.Protocols.UC
