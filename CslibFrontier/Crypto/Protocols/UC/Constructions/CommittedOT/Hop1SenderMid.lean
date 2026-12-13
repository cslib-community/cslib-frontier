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
# Hop 1 (`comOTProtocol` ↔ `midMachine`): Coin-Flip and Deterministic Sender Phases

This internal proof-support module proves exact `0`-error single-step `midKernel` intertwining
for `coinCommit`, `coinOpen`, all deterministic `senderStep` phases (`waitRecvRot`, `auditVerify`,
`waitDelta`, `verifyZ`, `verifyCirc`, `waitFinal`, and no-ops), and `deliverCoinR`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Part 1: Eager `coinCommit` -/

/-- The Stage-1 mask slot `uSlot c κ ot'` is disjoint from every in-range coin-commit slot
`cSSlot c κ otId j k`. -/
theorem uSlot_ne_cSSlot {c κ ot' otId j k : ℕ} (hplt : pairIdx κ j k < numPairs κ) :
    uSlot c κ ot' ≠ cSSlot c κ otId j k := by
  intro h
  have h1' := congrArg (slotOff c κ) h
  have hU : uSlot c κ ot' = otBase c κ ot' + 9 * numPairs κ := rfl
  have hC : cSSlot c κ otId j k = otBase c κ otId + (4 * numPairs κ + pairIdx κ j k) := by
    unfold cSSlot; omega
  rw [hU, hC, slotOff_eq_of_offset (by unfold comOTStride; omega),
    slotOff_eq_of_offset (by unfold comOTStride; omega)] at h1'
  omega

private theorem effA_congr_tapeA {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2} {otId : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {tr : SlotTrack} {t₁ t₂ : SlotTape κ}
    (hA : t₁.a = t₂.a) (rIdx : ℕ) (β : Bool) :
    effA C c κ sender otId sim ideal tr t₁ rIdx β =
      effA C c κ sender otId sim ideal tr t₂ rIdx β := by
  have hraw : ∀ r b, rawA sim κ sender otId t₁ r b = rawA sim κ sender otId t₂ r b :=
    fun r b => by unfold rawA; rw [hA]
  have hbo : ∀ j br, blockOthers C κ sender otId sim tr t₁ j br =
      blockOthers C κ sender otId sim tr t₂ j br := fun j br =>
    xorRange_congr fun k _ => by split_ifs <;> [rfl; exact hraw _ _]
  have hb0 : ∀ br, block0Val C κ sender otId sim ideal tr t₁ br =
      block0Val C κ sender otId sim ideal tr t₂ br := fun br => by
    unfold block0Val; dsimp only; split_ifs
    · rfl
    · rw [hbo 0 br]; congr 1
      cases pivOf C sender tr 0 with | none => rfl | some _ => exact hraw _ _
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
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .coinCommit d idx) (hidx : idx < numPairs κ)
    (v : Bool) (τ : FullTape (otCap κ) κ) :
    realOf C (cap κ) (otCap κ) κ sim ideal track
        ((lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ v) =
      realOf C (cap κ) (otCap κ) κ sim ideal track τ := by
  let τ' := (lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ v
  have hS0 := hInv.senderSlot sender hs otId hot
  have hC0 : (track sender otId).sOpenedCoin = 0 := by simpa [hph] using hS0.sOpenedCoinEq
  have hSameOther : ∀ s' ot',
      (getSlotTape τ' s' ot').a = (getSlotTape τ s' ot').a ∧
      (getSlotTape τ' s' ot').b = (getSlotTape τ s' ot').b ∧
      (getSlotTape τ' s' ot').u = (getSlotTape τ s' ot').u := fun s' ot' => by
    dsimp only [τ', lensCS]; rw [getSlotTape_update_eq]; split_ifs <;> simp
  have hA : ∀ s' ot' r b,
      effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r b :=
    fun s' ot' => effA_congr_tapeA (hSameOther s' ot').1
  have hU : ∀ s' ot', effU s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') =
      effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' => by
    unfold effU; rw [(hSameOther s' ot').2.2]
  have hB : ∀ s' ot' r, effB C κ s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') r =
      effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r := fun s' ot' r => by
    unfold effB; dsimp only; rw [hU, (hSameOther s' ot').2.1]
  have hY : ∀ s' ot' r,
      effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r :=
    fun s' ot' r => by unfold effY; dsimp only; rw [hB]; split_ifs <;> [rfl; exact hA ..]
  have hZ : ∀ s' ot', effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') =
      effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' =>
    funext fun j => by
      unfold effZ effBlockY; dsimp only
      by_cases hj : j < majWidth κ
      · simp only [hj, ↓reduceIte]; rw [xorRange_congr fun k _ => hY s' ot' _, hU]
      · simp only [hj, ↓reduceIte]
  have hCSNe : ∀ s' ot' p, (s' = sender → ot' = otId → p ≠ idx) →
      effCS κ (track s' ot') (getSlotTape τ' s' ot') p =
        effCS κ (track s' ot') (getSlotTape τ s' ot') p := by
    intro s' ot' p hne
    by_cases hso : s' = sender ∧ ot' = otId
    · rcases hso with ⟨rfl, rfl⟩
      unfold effCS; split_ifs with h1 h2
      · rfl
      · simp only [τ', lensCS, getSlotTape, hot, ↓reduceDIte, updateSlotTape_self]
        have hfin : (⟨p, h2⟩ : Fin (numPairs κ)) ≠ ⟨idx, hidx⟩ :=
          fun h => hne rfl rfl (congrArg Fin.val h)
        exact Function.update_of_ne hfin _ _
      · rfl
    · have hl : getSlotTape τ' s' ot' = getSlotTape τ s' ot' := by
        dsimp only [τ', lensCS]; exact getSlotTape_update_of_ne τ (by tauto) _
      rw [hl]
  have hτ' : (lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ v = τ' := rfl
  rw [hτ']
  refine realOf_ext (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (fun s' ot' => by
      unfold realSenderPhase; by_cases hs' : s' ∈ C
      · simp [hs']
      · simp only [hs', ↓reduceIte]
        by_cases hso : s' = sender ∧ ot' = otId
        · obtain ⟨hsEq, hotEq⟩ := hso; subst s'; subst ot'; simp only [hph]
          congr 1; unfold realSenderData; dsimp only; congr 1
          · funext r; split_ifs <;> [exact hA ..; rfl]
          · funext r; split_ifs <;> [exact hA ..; rfl]
          · funext p; split_ifs with hp
            · exact hCSNe sender otId p fun _ _ => by omega
            · rfl
        · have hl : getSlotTape τ' s' ot' = getSlotTape τ s' ot' := by
            dsimp only [τ', lensCS]; exact getSlotTape_update_of_ne τ (by tauto) _
          rw [hl])
    (fun s' ot' => by
      have hmk : ∀ d nb ny hu nw,
          realRecvData C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot')
            d nb ny hu nw =
          realRecvData C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot')
            d nb ny hu nw := fun d nb ny hu nw => by
        unfold realRecvData effWire; simp only [hB, hY, hU, hZ]
      unfold realRecvPhase; simp only [hmk])
    (fun p => by
      unfold realBank; by_cases hpC : p ∈ C
      · simp [hpC]
      · simp only [hpC, ↓reduceIte, HComState.mk.injEq, true_and, and_true]
        funext id; by_cases hid : id < cap κ
        · simp [hid]
        · simp only [hid, ↓reduceIte]
          cases hBit : (sim.simHCom.hcom.bank p).bits id
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            have hlt := (hInv.bankRel p).simBitsLt id (by simp [hBit])
            unfold effScratchBit effScratchOff; dsimp only
            split_ifs with h1 h2 h3 h4 h5 h6
            · exact hA ..
            · refine hCSNe p (slotOTId (cap κ) κ id) _ fun hpEq hotEq hpeq => ?_
              subst hpEq
              have hOcc := (hInv.bankRel p).honestScratchBits hpC id (by omega) hlt false (by
                simp only [scratchOcc, h1, h2, ↓reduceIte, hotEq, hph, senderCSLim, hpeq,
                  lt_self_iff_false, decide_false])
              rw [hBit] at hOcc; cases hOcc
            · exact hB ..
            · exact hY ..
            · exact hU ..
            · exact congrFun (hZ ..) _
            · unfold effWire; rw [hZ])
    (fun _ _ => rfl)
    (fun dir sid => by unfold realFotEntry; simp only [hA, hB])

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
  have hCSGe : ¬(cSSlot (cap κ) κ otId j k < cap κ) := by unfold cSSlot otBase; omega
  have hCSNone : (sim.simHCom.hcom.bank sender).bits (cSSlot (cap κ) κ otId j k) = none := by
    have hEq : cSSlot (cap κ) κ otId j k = otBase (cap κ) κ otId + (4 * numPairs κ + idx) := by
      unfold cSSlot; rw [Nat.add_assoc, hPairEq]
    have hOcc := (hInv.bankRel sender).honestScratchBits hs (cSSlot (cap κ) κ otId j k)
      (by omega) hCSLt false (by
        rw [hEq, slotOTId_eq_of_offset (by unfold comOTStride; omega),
          slotOff_eq_of_offset (by unfold comOTStride; omega)]
        simp only [scratchOcc, show ¬(4 * numPairs κ + idx < 4 * numPairs κ) by omega,
          show 4 * numPairs κ + idx < 5 * numPairs κ by omega, ↓reduceIte, Nat.add_sub_cancel_left,
          hph, senderCSLim, lt_self_iff_false, decide_false])
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hOcc)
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
    rw [← PMF.bind_pure_comp]; congr 1; funext cS
    refine congrArg PMF.pure (congrArg (Prod.mk _) (congrArg (packReal cap otCap κ C) ?_))
    let τ' := L.set τ cS
    have hIndep : realOf C (cap κ) (otCap κ) κ sim ideal track τ' = real :=
      realOf_lensCS_indep_coinCommit hInv hs hot hph hidx cS τ
    have hEffCS : effCS κ (track sender otId) (getSlotTape τ' sender otId) idx = cS := by
      simp [effCS, hC0, hidx, τ', L, lensCS, getSlotTape, hot, updateSlotTape_self]
    have hCap' : (realBank C (cap κ) (otCap κ) κ sim ideal track τ' sender).cap =
        cap κ + otCap κ * comOTStride κ := by
      simp [realBank, hs, (hInv.bankRel sender).simCap]
    have hRCS' : (realBank C (cap κ) (otCap κ) κ sim ideal track τ' sender).bits
        (cSSlot (cap κ) κ otId j k) = none := by
      simp [realBank, hs, hCSGe, hCSNone]
    have hA_sim' : ∀ s' ot' r b,
        effA C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r b =
          effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b :=
      fun s' ot' => effA_congr rfl (fun _ => by
        by_cases h1 : 1 - s' = sender
        · rw [h1]; simp only [sim', s1, ComOTSimState.setSender, ComOTSimState.commitSlot,
            ComOTSimState.setBank, Function.update_self]
          exact Function.update_of_ne (uSlot_ne_cSSlot (pairIdx_lt hdec.1 hdec.2)) _ _
        · simp [sim', s1, ComOTSimState.setSender, ComOTSimState.commitSlot, ComOTSimState.setBank,
            Function.update_of_ne h1]) (fun _ _ => rfl) rfl
    have hY_sim' : ∀ s' ot' r,
        effY C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r =
          effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r :=
      fun s' ot' r => by unfold effY; dsimp only; split_ifs <;> [rfl; exact hA_sim' ..]
    have hZ_sim' : ∀ s' ot',
        effZ C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') =
          effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') :=
      fun s' ot' => funext fun j' => by
        unfold effZ effBlockY; dsimp only
        by_cases hj' : j' < majWidth κ
        · simp only [hj', ↓reduceIte]; rw [xorRange_congr fun k' _ => hY_sim' s' ot' _]
        · simp only [hj', ↓reduceIte]
    have hSS_self : sim'.simSender sender otId = next := by
      simp [sim', ComOTSimState.setSender]
    have hSS_ne : ∀ s' ot',
        s' ≠ sender ∨ ot' ≠ otId → sim'.simSender s' ot' = sim.simSender s' ot' :=
      fun s' ot' hne => setSender_ne s1 sender s' otId ot' next hne
    have hSR : sim'.simRecv = sim.simRecv := rfl
    have hSF : sim'.simFOT = sim.simFOT := rfl
    have hSB_self : sim'.simHCom.hcom.bank sender =
        { sim.simHCom.hcom.bank sender with
          bits := Function.update (sim.simHCom.hcom.bank sender).bits
            (cSSlot (cap κ) κ otId j k) (some false) } := by
      simp [sim', s1, ComOTSimState.setSender, ComOTSimState.commitSlot, ComOTSimState.setBank]
    have hSB_ne : ∀ p, p ≠ sender → sim'.simHCom.hcom.bank p = sim.simHCom.hcom.bank p :=
      fun p hp => by
        simp [sim', s1, ComOTSimState.setSender, ComOTSimState.commitSlot, ComOTSimState.setBank,
          Function.update_of_ne hp]
    have hD_j : idx / privRep κ = j := rfl
    have hD_k : idx % privRep κ = k := rfl
    have hCSLt' : cSSlot (cap κ) κ otId j k < cap κ + otCap κ * comOTStride κ := hCSLt
    have hτ' : L.set τ cS = τ' := rfl
    rw [← hIndep, hτ']
    dsimp only [realOf, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
      ComOTHybridState.setSender, decodePair]
    simp only [hD_j, hD_k, hCap', hRCS']
    simp only [hCSLt', decide_true, Option.isNone_none, Bool.and_self, ↓reduceIte]
    rw [RealFlatState.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [ComOTHybridState.mk.injEq]
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · funext s' ot'; by_cases hEq : s' = sender ∧ ot' = otId
        · obtain ⟨hsEq, hotEq⟩ := hEq; subst s'; subst ot'
          simp only [Function.update_self, realSenderPhase, hs, ↓reduceIte, hSS_self, next]
          have hT : realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
              (getSlotTape τ' sender otId) d (numRots κ) idx =
              realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
                (getSlotTape τ sender otId) d (numRots κ) idx := by
            have hP := congrFun (congrFun (congrArg (fun x =>
                x.hyb.senderPhase) hIndep) sender) otId
            simpa [real, realOf, realSenderPhase, hs, hph] using hP
          have hDataEq : realSenderData C (cap κ) κ sender otId sim' ideal (track sender otId)
              (getSlotTape τ' sender otId) d (numRots κ) (idx + 1) =
              { realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
                  (getSlotTape τ sender otId) d (numRots κ) idx with
                cSBits := Function.update (realSenderData C (cap κ) κ sender otId sim ideal
                  (track sender otId) (getSlotTape τ sender otId) d (numRots κ) idx).cSBits idx
                    cS } := by
            rw [← hT]; unfold realSenderData; dsimp only; congr 1
            · funext r; split_ifs <;> [exact hA_sim' ..; rfl]
            · funext r; split_ifs <;> [exact hA_sim' ..; rfl]
            · funext p; by_cases hp : p = idx
              · subst hp; simp [hEffCS]
              · rw [Function.update_of_ne hp]
                by_cases hlt : p < idx
                · simp [hlt, show p < idx + 1 by omega]
                · simp [hlt, show ¬(p < idx + 1) by omega]
          by_cases hNext : idx + 1 < numPairs κ
          · simp only [hNext, ↓reduceIte]
            exact congrArg (fun x => SenderOTPhase.coinCommit x _) hDataEq.symm
          · have hEqN : idx + 1 = numPairs κ := by omega
            simp only [hNext, ↓reduceIte]
            have hDataEq' := hDataEq
            rw [hEqN] at hDataEq'
            exact congrArg (fun x => SenderOTPhase.waitCoinR x 0) hDataEq'.symm
        · have hne : s' ≠ sender ∨ ot' ≠ otId := not_and_or.mp hEq
          have hUpd : ∀ v, Function.update (fun s ot => realSenderPhase C (cap κ) κ s ot sim ideal
                (track s ot) (getSlotTape τ' s ot)) sender
              (Function.update (fun ot => realSenderPhase C (cap κ) κ sender ot sim ideal
                (track sender ot) (getSlotTape τ' sender ot)) otId v) s' ot' =
              realSenderPhase C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s'
                ot') := by
            intro v
            exact update₂_of_ne _ sender s' otId ot' _ hne
          rw [hUpd]; simp only [realSenderPhase, realSenderData, hSS_ne s' ot' hne, hA_sim']
      · funext s' ot'; simp only [realRecvPhase, realRecvData, effWire, hSR, hY_sim', hZ_sim']
    · rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
      refine ⟨?_, rfl⟩
      funext p; by_cases hps : p = sender
      · subst p; rw [Function.update_self]; unfold realBank
        simp only [hs, ↓reduceIte, hSB_self, (hInv.bankRel sender).simCap, HComState.mk.injEq,
          true_and, and_true]
        funext id; by_cases hEq : id = cSSlot (cap κ) κ otId j k
        · subst hEq
          have hSc : effScratchBit C (cap κ) (otCap κ) κ sim' ideal track τ' sender
              (cSSlot (cap κ) κ otId j k) =
              effCS κ (track sender otId) (getSlotTape τ' sender otId) (pairIdx κ j k) :=
            effScratchBit_cSSlot C (cap κ) (otCap κ) κ sim' ideal track τ' sender (otId := otId)
              hdec.1 hdec.2
          rw [hPairEq, hEffCS] at hSc; simp [hCSGe, hSc]
        · simp only [Function.update_of_ne hEq]; by_cases hid : id < cap κ
          · simp [hid]
          · simp only [hid, ↓reduceIte]
            cases (sim.simHCom.hcom.bank sender).bits id
            · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
              unfold effScratchBit effScratchOff; dsimp only; split_ifs
              · exact (hA_sim' ..).symm
              · rfl
              · rfl
              · exact (hY_sim' ..).symm
              · rfl
              · exact (congrFun (hZ_sim' ..) _).symm
              · unfold effWire; rw [hZ_sim']
      · rw [Function.update_of_ne hps]; unfold realBank; by_cases hpC : p ∈ C
        · simp [hpC, hSB_ne p hps]
        · simp only [hpC, ↓reduceIte, hSB_ne p hps, HComState.mk.injEq, true_and, and_true]
          funext id; by_cases hid : id < cap κ
          · simp [hid]
          · simp only [hid, ↓reduceIte]
            cases (sim.simHCom.hcom.bank p).bits id
            · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
              unfold effScratchBit effScratchOff; dsimp only; split_ifs
              · exact (hA_sim' ..).symm
              · rfl
              · rfl
              · exact (hY_sim' ..).symm
              · rfl
              · exact (congrFun (hZ_sim' ..) _).symm
              · unfold effWire; rw [hZ_sim']
    · funext dir sid'; simp only [realFotEntry, hSF, hA_sim']
  simp_rw [hPt]
  exact L.uniform_bind_eager fun τ =>
    ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track τ))

/-! ### Part 2: Lazy `coinOpen` via `BoolLens.uniform_bind_of_set` and `ensureABit` -/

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
    have hGet : ∀ τ, rawA sim κ sender otId (getSlotTape τ sender otId) rIdx β = L.get τ := by
      intro τ; simp [rawA, hAB, hrIdx, L, lensA, getSlotTape, hot]
    simp_rw [hGet]
    rw [L.uniform_bind_of_set (fun v τ => F v sim τ)]
    congr 1; funext v; congr 1; funext τ
    exact (hF hAB v τ).symm

private theorem realOf_openCS_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} {otId idx : ℕ} (hot : otId < otCap κ) (hidx : idx < numPairs κ)
    (hC : (track sender otId).sOpenedCoin = idx) (hAl : (track sender otId).sOpenedAlign = 1)
    (hE : (track sender otId).sOpenedE = false) (cS : Bool) (τ : FullTape (otCap κ) κ) :
    let tr1 : SlotTrack := { track sender otId with
      sOpenedCoin := idx + 1, sCS := Function.update (track sender otId).sCS idx cS }
    realOf C (cap κ) (otCap κ) κ sim ideal (track.set sender otId tr1) τ =
      realOf C (cap κ) (otCap κ) κ sim ideal track
        ((lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ cS) := by
  intro tr1
  let τ' := (lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ cS
  have hSameOther : ∀ s' ot',
      (getSlotTape τ' s' ot').a = (getSlotTape τ s' ot').a ∧
      (getSlotTape τ' s' ot').b = (getSlotTape τ s' ot').b ∧
      (getSlotTape τ' s' ot').u = (getSlotTape τ s' ot').u := fun s' ot' => by
    dsimp only [τ', lensCS]; rw [getSlotTape_update_eq]; split_ifs <;> simp
  have hCS : ∀ s' ot' p,
      effCS κ ((track.set sender otId tr1) s' ot') (getSlotTape τ s' ot') p =
        effCS κ (track s' ot') (getSlotTape τ' s' ot') p := fun s' ot' p => by
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩
      simp only [MidTrack.set, Function.update_self]; unfold effCS
      by_cases hlt : p < idx
      · have hne : p ≠ idx := by omega
        simp [tr1, hC, hlt, show p < idx + 1 by omega, Function.update_of_ne hne]
      · by_cases heq : p = idx
        · subst heq
          simp [tr1, hC, hidx, τ', lensCS, getSlotTape, hot, updateSlotTape_self]
        · have hge : ¬(p < idx + 1) := by omega
          simp only [tr1, hC, hlt, hge, ↓reduceIte]
          split_ifs with hp
          · simp only [τ', lensCS, getSlotTape, hot, ↓reduceDIte, updateSlotTape_self]
            have hfin : (⟨p, hp⟩ : Fin (numPairs κ)) ≠ ⟨idx, hidx⟩ :=
              fun h => heq (congrArg Fin.val h)
            exact (Function.update_of_ne hfin _ _).symm
          · rfl
    · rw [MidTrack.set_ne track sender s' otId ot' tr1 (not_and_or.mp h)]
      have hl : getSlotTape τ' s' ot' = getSlotTape τ s' ot' := by
        dsimp only [τ', lensCS]; exact getSlotTape_update_of_ne τ (by tauto) _
      rw [hl]
  have hA : ∀ s' ot' r b,
      effA C (cap κ) κ s' ot' sim ideal ((track.set sender otId tr1) s' ot') (getSlotTape τ s' ot')
        r b =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b :=
    fun s' ot' r b => by
      by_cases h : s' = sender ∧ ot' = otId
      · obtain ⟨hsEq, hotEq⟩ := h; subst s'; subst ot'
        simp only [MidTrack.set, Function.update_self]
        rw [effA_eq_rawA_of_before_align (by simp [tr1, hAl]) (by simp [tr1, hE]),
          effA_eq_rawA_of_before_align (by omega) hE]
        unfold rawA; rw [(hSameOther sender otId).1]
      · rw [MidTrack.set_ne track sender s' otId ot' tr1 (not_and_or.mp h)]
        exact effA_congr_tapeA (hSameOther s' ot').1.symm r b
  have hU : ∀ s' ot',
      effU s' ot' ideal ((track.set sender otId tr1) s' ot') (getSlotTape τ s' ot') =
        effU s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') := fun s' ot' => by
    unfold effU; rw [(hSameOther s' ot').2.2]
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩; simp [MidTrack.set, tr1]
    · rw [MidTrack.set_ne track sender s' otId ot' tr1 (not_and_or.mp h)]
  have hB : ∀ s' ot' r,
      effB C κ s' ot' ideal ((track.set sender otId tr1) s' ot') (getSlotTape τ s' ot') r =
        effB C κ s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') r := fun s' ot' r => by
    unfold effB; dsimp only; rw [hU, (hSameOther s' ot').2.1]
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩; simp [MidTrack.set, tr1]
    · rw [MidTrack.set_ne track sender s' otId ot' tr1 (not_and_or.mp h)]
  have hY : ∀ s' ot' r,
      effY C (cap κ) κ s' ot' sim ideal ((track.set sender otId tr1) s' ot') (getSlotTape τ s' ot')
        r =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r :=
    fun s' ot' r => by unfold effY; dsimp only; rw [hB]; split_ifs <;> [rfl; exact hA ..]
  have hZ : ∀ s' ot',
      effZ C (cap κ) κ s' ot' sim ideal ((track.set sender otId tr1) s' ot') (getSlotTape τ s'
        ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') := fun s' ot' =>
    funext fun j => by
      unfold effZ effBlockY; dsimp only
      by_cases hj : j < majWidth κ
      · simp only [hj, ↓reduceIte]; rw [xorRange_congr fun k _ => hY s' ot' _, hU]
        by_cases h : s' = sender ∧ ot' = otId
        · rcases h with ⟨rfl, rfl⟩; simp [MidTrack.set, tr1]
        · rw [MidTrack.set_ne track sender s' otId ot' tr1 (not_and_or.mp h)]
      · simp only [hj, ↓reduceIte]
  have hτ' : (lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ cS = τ' := rfl
  rw [hτ']
  refine realOf_ext (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (fun s' ot' => by unfold realSenderPhase realSenderData; dsimp only; simp only [hA, hCS])
    (fun s' ot' => by unfold realRecvPhase realRecvData effWire; dsimp only; simp only [hB, hY, hU,
      hZ])
    (fun p => by
      unfold realBank; by_cases hpC : p ∈ C
      · simp [hpC]
      · simp only [hpC, ↓reduceIte, HComState.mk.injEq, true_and, and_true]
        funext id; by_cases hid : id < cap κ
        · simp [hid]
        · simp only [hid, ↓reduceIte]
          cases (sim.simHCom.hcom.bank p).bits id
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            unfold effScratchBit effScratchOff; dsimp only; split_ifs
            · exact hA ..
            · exact hCS ..
            · exact hB ..
            · exact hY ..
            · exact hU ..
            · exact congrFun (hZ ..) _
            · unfold effWire; rw [hZ])
    (fun _ _ => rfl)
    (fun dir sid => by unfold realFotEntry; simp only [hA, hB])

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
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  have hCSOcc : ((sim.simHCom.hcom.bank sender).bits (cSSlot (cap κ) κ otId j k)).isSome =
      true := by
    have hlt := cSSlot_lt (c := cap κ) (oc := otCap κ) hot hdec.1 hdec.2
    have hEq : cSSlot (cap κ) κ otId j k = otBase (cap κ) κ otId + (4 * numPairs κ + idx) := by
      unfold cSSlot; rw [Nat.add_assoc, hPairEq]
    exact (hInv.bankRel sender).honestScratchBits hs _ (by unfold cSSlot otBase; omega) hlt true (by
      rw [hEq, slotOTId_eq_of_offset (by unfold comOTStride; omega),
        slotOff_eq_of_offset (by unfold comOTStride; omega)]
      simp only [scratchOcc, show ¬(4 * numPairs κ + idx < 4 * numPairs κ) by omega,
        show 4 * numPairs κ + idx < 5 * numPairs κ by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        hph, senderCSLim, hidx, decide_true])
  have hAOcc : ∀ side β,
      ((sim.simHCom.hcom.bank sender).bits (aSlot (cap κ) κ otId j k side β)).isSome = true := by
    intro side β
    have hrot := rotIdx_lt hdec.1 hdec.2 side
    have hlt : aSlot (cap κ) κ otId j k side β < cap κ + otCap κ * comOTStride κ := by
      cases β
      · exact a0Slot_lt hot hdec.1 hdec.2
      · exact a1Slot_lt hot hdec.1 hdec.2
    have hGe : cap κ ≤ aSlot (cap κ) κ otId j k side β := by
      cases β <;> unfold aSlot a0Slot a1Slot otBase <;> simp <;> omega
    exact (hInv.bankRel sender).honestScratchBits hs _ hGe hlt true (by
      cases β
      · have hEq : aSlot (cap κ) κ otId j k side false =
            otBase (cap κ) κ otId + 2 * rotIdx κ j k side := rfl
        have hrotJ : rotIdx κ j k side < numRots κ := hrot
        have hrot' : rotIdx κ j k side < 2 * numPairs κ := by
          unfold numRots at hrotJ; exact hrotJ
        rw [hEq, slotOTId_eq_of_offset (by unfold comOTStride; omega),
          slotOff_eq_of_offset (by unfold comOTStride; omega)]
        simp only [scratchOcc, show 2 * rotIdx κ j k side < 4 * numPairs κ by omega,
          ↓reduceIte, hph, senderRotLim,
            show 2 * rotIdx κ j k side / 2 = rotIdx κ j k side by omega,
          hrotJ, decide_true]
      · have hEq : aSlot (cap κ) κ otId j k side true =
            otBase (cap κ) κ otId + (2 * rotIdx κ j k side + 1) := by
          unfold aSlot a1Slot; simp only [↓reduceIte]; omega
        have hrotJ : rotIdx κ j k side < numRots κ := hrot
        have hrot' : rotIdx κ j k side < 2 * numPairs κ := by
          unfold numRots at hrotJ; exact hrotJ
        rw [hEq, slotOTId_eq_of_offset (by unfold comOTStride; omega),
          slotOff_eq_of_offset (by unfold comOTStride; omega)]
        simp only [scratchOcc, show 2 * rotIdx κ j k side + 1 < 4 * numPairs κ by omega,
          ↓reduceIte, hph, senderRotLim,
          show (2 * rotIdx κ j k side + 1) / 2 = rotIdx κ j k side by omega, hrotJ, decide_true])
  let stepReal : Bool → Bool → Bool → RealFlatState → RealFlatState := fun cS a0 a1 real =>
    let cBit := cS ^^ d.cRBits idx
    let nextPh := match real.hyb.senderPhase sender otId with
      | .coinOpen rd _ =>
        if idx + 1 < numPairs κ then SenderOTPhase.coinOpen rd (idx + 1) else .auditVerify rd 0
      | ph => ph
    let b0 := real.hcom.hcom.bank sender
    let op' := Function.update (Function.update (Function.update b0.opened
      [cSSlot (cap κ) κ otId j k] (some cS))
      [a0Slot (cap κ) κ otId j k cBit] (some a0))
      [a1Slot (cap κ) κ otId j k cBit] (some a1)
    { real with
      hyb := real.hyb.setSender sender otId nextPh
      hcom := { real.hcom with
        hcom := { bank := Function.update real.hcom.hcom.bank sender { b0 with opened := op' } } } }
  -- Step 1: Pointwise real execution is pure and reads `(L_cS.get τ, rawA audIdx false, rawA audIdx
  -- true)`.
  have hRealPt : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let cS := (lensCS sender ⟨otId, hot⟩ ⟨idx, hidx⟩).get τ
      let audIdx := rotIdx κ j k (cS ^^ d.cRBits idx)
      let a0 := rawA sim κ sender otId (getSlotTape τ sender otId) audIdx false
      let a1 := rawA sim κ sender otId (getSlotTape τ sender otId) audIdx true
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (stepReal cS a0 a1 real)) := by
    intro τ real cS audIdx a0 a1
    have hPh : real.hyb.senderPhase sender otId =
        .coinOpen (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) idx := by
      simp [real, realOf, realSenderPhase, hs, hph]
    have hcSEq : (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)).cSBits idx = cS := by
      simp [realSenderData, hidx, effCS, hC0, cS, lensCS, getSlotTape, hot]
    have hcSBit : (real.hcom.hcom.bank sender).bits (cSSlot (cap κ) κ otId j k) = some cS := by
      have hGe : ¬(cSSlot (cap κ) κ otId j k < cap κ) := by unfold cSSlot otBase; omega
      have hSc : effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ sender
          (cSSlot (cap κ) κ otId j k) =
          effCS κ (track sender otId) (getSlotTape τ sender otId) (pairIdx κ j k) :=
        effScratchBit_cSSlot C (cap κ) (otCap κ) κ sim ideal track τ sender (otId := otId)
          hdec.1 hdec.2
      rw [hPairEq] at hSc
      simp only [real, realOf, realBank, hs, ↓reduceIte, hGe, hCSOcc, hSc]
      simp [effCS, hC0, hidx, cS, lensCS, getSlotTape, hot]
    have ha0Bit : (real.hcom.hcom.bank sender).bits
        (a0Slot (cap κ) κ otId j k (cS ^^ d.cRBits idx)) = some a0 := by
      have hGe : ¬(a0Slot (cap κ) κ otId j k (cS ^^ d.cRBits idx) < cap κ) := by
        unfold a0Slot otBase; omega
      have hSc : effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ sender
          (a0Slot (cap κ) κ otId j k (cS ^^ d.cRBits idx)) =
          effA C (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId)
            (rotIdx κ j k (cS ^^ d.cRBits idx)) false := by
        simpa only [aSlot, Bool.false_eq_true, ↓reduceIte] using
          effScratchBit_aSlot C (cap κ) (otCap κ) κ sim ideal track τ sender (otId := otId)
            hdec.1 hdec.2 (cS ^^ d.cRBits idx) false
      have hOcc := hAOcc (cS ^^ d.cRBits idx) false
      simp only [aSlot, Bool.false_eq_true, ↓reduceIte] at hOcc
      simp only [real, realOf, realBank, hs, ↓reduceIte, hGe, hOcc, hSc]
      rw [effA_eq_rawA_of_before_align (by omega) hEF]
    have ha1Bit : (real.hcom.hcom.bank sender).bits
        (a1Slot (cap κ) κ otId j k (cS ^^ d.cRBits idx)) = some a1 := by
      have hGe : ¬(a1Slot (cap κ) κ otId j k (cS ^^ d.cRBits idx) < cap κ) := by
        unfold a1Slot otBase; omega
      have hSc : effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ sender
          (a1Slot (cap κ) κ otId j k (cS ^^ d.cRBits idx)) =
          effA C (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId)
            (rotIdx κ j k (cS ^^ d.cRBits idx)) true := by
        simpa only [aSlot, ↓reduceIte] using
          effScratchBit_aSlot C (cap κ) (otCap κ) κ sim ideal track τ sender (otId := otId)
            hdec.1 hdec.2 (cS ^^ d.cRBits idx) true
      have hOcc := hAOcc (cS ^^ d.cRBits idx) true
      simp only [aSlot, ↓reduceIte] at hOcc
      simp only [real, realOf, realBank, hs, ↓reduceIte, hGe, hOcc, hSc]
      rw [effA_eq_rawA_of_before_align (by omega) hEF]
    have hD_j : idx / privRep κ = j := rfl
    have hD_k : idx % privRep κ = k := rfl
    have hrdCR : (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)).cRBits idx = d.cRBits idx := rfl
    simp only [handleSenderStep, hPh, hcSEq, hrdCR, hD_j, hD_k,
      ProbOracleComp.runWith_bind, realSubOracle_qHCom hs, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    congr 1; congr 1
    dsimp only [stepReal, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
      HComState.allCommitted, xorBits]
    simp only [hPh, Function.update_self, hcSBit, ha0Bit, ha1Bit, List.all_cons, List.all_nil,
      Option.isSome_some, Bool.and_self, ↓reduceIte, List.foldl_cons, List.foldl_nil,
      Option.getD_some, Bool.false_xor, Function.update_idem]
  simp_rw [hRealPt]
  -- Step 2: Factor out `cS` via `(lensCS ...).uniform_bind_of_set` and rewrite to `track1`.
  let LcS := lensCS (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨idx, hidx⟩
  change (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map (fun τ =>
    ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (stepReal (LcS.get τ)
        (rawA sim κ sender otId (getSlotTape τ sender otId) (rotIdx κ j k (LcS.get τ ^^
          d.cRBits idx)) false)
        (rawA sim κ sender otId (getSlotTape τ sender otId) (rotIdx κ j k (LcS.get τ ^^
          d.cRBits idx)) true)
        (realOf C (cap κ) (otCap κ) κ sim ideal track τ)))) = _
  rw [LcS.uniform_bind_of_set (fun cS τ =>
    ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (stepReal cS
        (rawA sim κ sender otId (getSlotTape τ sender otId) (rotIdx κ j k (cS ^^
          d.cRBits idx)) false)
        (rawA sim κ sender otId (getSlotTape τ sender otId) (rotIdx κ j k (cS ^^
          d.cRBits idx)) true)
        (realOf C (cap κ) (otCap κ) κ sim ideal track τ))))]
  -- Expand RHS to `unifBool.eval.bind fun cS => ...`
  have hRhs : (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind
      (fun ((rOut, sim'), ideal') =>
        let track' := updateTrack C (cap κ) (otCap κ) κ
          (.inr (.outer (.senderStep sender otId))) sim sim' track
        (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ))) =
      unifBool.eval.bind fun cS =>
        let cBit := cS ^^ d.cRBits idx
        let audIdx := rotIdx κ j k cBit
        (ProbOracleComp.runWith (idealPureOracle C)
            (ensureABit sender otId audIdx false sim) ideal).bind fun ((a0, s1), _) =>
          (ProbOracleComp.runWith (idealPureOracle C)
              (ensureABit sender otId audIdx true s1) ideal).bind fun ((a1, s2), _) =>
            (ProbOracleComp.runWith (idealPureOracle C)
                (if r ∈ C then do
                  let survIdx := rotIdx κ j k (!cBit)
                  let bSurv := (rBank.bits (bSlot (cap κ) κ otId j k (!cBit))).getD false
                  let (_, s') ← ensureABit sender otId survIdx bSurv s2
                  pure s'
                else pure s2) ideal).bind fun (s3, _) =>
              let s4 := ((s3.openSlot sender [cSSlot (cap κ) κ otId j k] cS).openSlot
                sender [a0Slot (cap κ) κ otId j k cBit] a0).openSlot
                sender [a1Slot (cap κ) κ otId j k cBit] a1
              let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
              let next := if idx + 1 < numPairs κ then .coinOpen d' (idx + 1) else .auditVerify d' 0
              let sim' := s4.setSender sender otId next
              let track' := updateTrack C (cap κ) (otCap κ) κ
                (.inr (.outer (.senderStep sender otId))) sim sim' track
              (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
                ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
                  packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track' τ)) := by
    dsimp only [simComp]
    rw [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    congr 1; funext cS
    rw [ProbOracleComp.runWith_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨a0, s1⟩, id1⟩ h1 => ?_
    obtain ⟨rfl, _⟩ := runWith_ensureABit h1
    rw [ProbOracleComp.runWith_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨a1, s2⟩, id2⟩ h2 => ?_
    obtain ⟨hid2, _⟩ := runWith_ensureABit h2; subst id2
    by_cases hrC : r ∈ C
    · simp only [hrC, ↓reduceIte, ProbOracleComp.runWith_bind, PMF.bind_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨_, s3⟩, id3⟩ h3 => ?_
      obtain ⟨hid3, _⟩ := runWith_ensureABit h3; subst id3
      simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    · simp only [hrC, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
        PMF.pure_bind]
  rw [hRhs]; congr 1; funext cS
  let cBit := cS ^^ d.cRBits idx
  let audIdx := rotIdx κ j k cBit
  let survIdx := rotIdx κ j k (!cBit)
  have haudLt : audIdx < numRots κ := rotIdx_lt hdec.1 hdec.2 cBit
  have hsurvLt : survIdx < numRots κ := rotIdx_lt hdec.1 hdec.2 (!cBit)
  let tr1 : SlotTrack := { track sender otId with
    sOpenedCoin := idx + 1, sCS := Function.update (track sender otId).sCS idx cS }
  let track1 := track.set sender otId tr1
  have hStepCS : ∀ τ : FullTape (otCap κ) κ,
      rawA sim κ sender otId (getSlotTape (LcS.set τ cS) sender otId) audIdx false =
        rawA sim κ sender otId (getSlotTape τ sender otId) audIdx false ∧
      rawA sim κ sender otId (getSlotTape (LcS.set τ cS) sender otId) audIdx true =
        rawA sim κ sender otId (getSlotTape τ sender otId) audIdx true ∧
      realOf C (cap κ) (otCap κ) κ sim ideal track (LcS.set τ cS) =
        realOf C (cap κ) (otCap κ) κ sim ideal track1 τ := fun τ =>
    ⟨by unfold rawA; simp [LcS, lensCS, getSlotTape, hot, updateSlotTape_self],
     by unfold rawA; simp [LcS, lensCS, getSlotTape, hot, updateSlotTape_self],
     (realOf_openCS_eq hot hidx hC0 hAl1 hEF cS τ).symm⟩
  have hMap1 : (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map (fun τ =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (stepReal cS
            (rawA sim κ sender otId (getSlotTape (LcS.set τ cS) sender otId) audIdx false)
            (rawA sim κ sender otId (getSlotTape (LcS.set τ cS) sender otId) audIdx true)
            (realOf C (cap κ) (otCap κ) κ sim ideal track (LcS.set τ cS))))) =
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (stepReal cS
            (rawA sim κ sender otId (getSlotTape τ sender otId) audIdx false)
            (rawA sim κ sender otId (getSlotTape τ sender otId) audIdx true)
            (realOf C (cap κ) (otCap κ) κ sim ideal track1 τ))) := by
    congr 1; funext τ; rw [(hStepCS τ).1, (hStepCS τ).2.1, (hStepCS τ).2.2]
  rw [hMap1]
  -- Step 3: Chain `ensureABit` for `a0`, `a1`, and (if `r ∈ C`) `aSurv`!
  have hChainA0 : (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map (fun τ =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (stepReal cS
            (rawA sim κ sender otId (getSlotTape τ sender otId) audIdx false)
            (rawA sim κ sender otId (getSlotTape τ sender otId) audIdx true)
            (realOf C (cap κ) (otCap κ) κ sim ideal track1 τ)))) =
      (ProbOracleComp.runWith (idealPureOracle C)
          (ensureABit sender otId audIdx false sim) ideal).bind fun ((a0, s1), _) =>
        (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (stepReal cS a0
              (rawA s1 κ sender otId (getSlotTape τ sender otId) audIdx true)
              (realOf C (cap κ) (otCap κ) κ s1 ideal track1 τ))) := by
    exact ensureABit_uniform_eq hot haudLt false
      (fun a0 s τ => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (stepReal cS a0
          (rawA s κ sender otId (getSlotTape τ sender otId) audIdx true)
          (realOf C (cap κ) (otCap κ) κ s ideal track1 τ))))
      (fun hnone v τ => by
        have hR1 : rawA (sim.setABit sender otId audIdx false v) κ sender otId
            (getSlotTape τ sender otId) audIdx true =
            rawA sim κ sender otId
              (getSlotTape ((lensA sender ⟨otId, hot⟩ ⟨audIdx, haudLt⟩ false).set τ v) sender otId)
              audIdx true := by
          unfold rawA
          rw [setABit_ne sim sender sender otId otId audIdx audIdx false true v
            (Or.inr (Or.inr (Or.inr Bool.false_ne_true.symm)))]
          cases sim.simABits sender otId audIdx true with
          | some _ => rfl
          | none =>
            simp only [haudLt, ↓reduceDIte, lensA, getSlotTape, hot, updateSlotTape_self,
              Function.update_self, Function.update_of_ne Bool.false_ne_true.symm]
        rw [hR1, realOf_setABit_eq hot haudLt hnone])
  rw [hChainA0]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨a0, s1⟩, id1⟩ h1 => ?_
  obtain ⟨hid1, h1H, h1F, h1S, h1R, _, _, h1CR, _⟩ := runWith_ensureABit h1; subst id1
  dsimp only
  have hChainA1 : (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map (fun τ =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (stepReal cS a0
            (rawA s1 κ sender otId (getSlotTape τ sender otId) audIdx true)
            (realOf C (cap κ) (otCap κ) κ s1 ideal track1 τ)))) =
      (ProbOracleComp.runWith (idealPureOracle C)
          (ensureABit sender otId audIdx true s1) ideal).bind fun ((a1, s2), _) =>
        (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (stepReal cS a0 a1
              (realOf C (cap κ) (otCap κ) κ s2 ideal track1 τ))) := by
    exact ensureABit_uniform_eq hot haudLt true
      (fun a1 s τ => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (stepReal cS a0 a1
          (realOf C (cap κ) (otCap κ) κ s ideal track1 τ))))
      (fun hnone v τ => by rw [realOf_setABit_eq hot haudLt hnone])
  rw [hChainA1]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨a1, s2⟩, id2⟩ h2 => ?_
  obtain ⟨hid2, h2H, h2F, h2S, h2R, _, _, h2CR, _⟩ := runWith_ensureABit h2; subst id2; dsimp only
  have hChainSurv : (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map (fun τ =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (stepReal cS a0 a1
            (realOf C (cap κ) (otCap κ) κ s2 ideal track1 τ)))) =
      (ProbOracleComp.runWith (idealPureOracle C)
          (if r ∈ C then do
            let survIdx := rotIdx κ j k (!cBit)
            let bSurv := (rBank.bits (bSlot (cap κ) κ otId j k (!cBit))).getD false
            let (_, s') ← ensureABit sender otId survIdx bSurv s2
            pure s'
          else pure s2) ideal).bind fun (s3, _) =>
        (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (stepReal cS a0 a1
              (realOf C (cap κ) (otCap κ) κ s3 ideal track1 τ))) := by
    by_cases hrC : r ∈ C
    · simp only [hrC, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
        PMF.bind_bind, PMF.pure_bind]
      let bSurv := (rBank.bits (bSlot (cap κ) κ otId j k (!cBit))).getD false
      exact ensureABit_uniform_eq hot hsurvLt bSurv
        (fun _ s τ => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (stepReal cS a0 a1
            (realOf C (cap κ) (otCap κ) κ s ideal track1 τ))))
        (fun hnone v τ => by rw [realOf_setABit_eq hot hsurvLt hnone])
    · simp only [hrC, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind]
  rw [hChainSurv]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨s3, id3⟩ h3 => ?_
  have hS3Meta : id3 = ideal ∧ s3.simHCom = sim.simHCom ∧ s3.simFOT = sim.simFOT ∧
      s3.simSender = sim.simSender ∧ s3.simRecv = sim.simRecv ∧
      s3.simSentCoinR = sim.simSentCoinR := by
    by_cases hrC : r ∈ C
    · simp only [hrC, ↓reduceIte, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at h3
      obtain ⟨⟨⟨_, s'⟩, id3'⟩, h3a, h3b⟩ := h3
      obtain ⟨hid3', h3H, h3F, h3S, h3R, _, _, h3CR, _⟩ := runWith_ensureABit h3a; subst id3'
      simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h3b
      obtain ⟨hs3, hid3⟩ := h3b; subst s'; subst id3
      exact ⟨rfl, h3H.trans (h2H.trans h1H), h3F.trans (h2F.trans h1F),
        h3S.trans (h2S.trans h1S), h3R.trans (h2R.trans h1R), h3CR.trans (h2CR.trans h1CR)⟩
    · simp only [hrC, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at h3
      obtain ⟨hs3, hid3⟩ := h3; subst s3; subst id3
      exact ⟨rfl, h2H.trans h1H, h2F.trans h1F, h2S.trans h1S, h2R.trans h1R, h2CR.trans h1CR⟩
  obtain ⟨hid3, h3H, h3F, h3S, h3R, h3CR⟩ := hS3Meta; subst id3; dsimp only
  -- Step 4: Match `stepReal cS a0 a1 (realOf s3 ideal track1 τ)` with `realOf sim' ideal track' τ`.
  congr 1; funext τ; congr 1; congr 1
  let s4 := ((s3.openSlot sender [cSSlot (cap κ) κ otId j k] cS).openSlot
    sender [a0Slot (cap κ) κ otId j k cBit] a0).openSlot
    sender [a1Slot (cap κ) κ otId j k cBit] a1
  let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
  let next :=
      if idx + 1 < numPairs κ then SimSenderPhase.coinOpen d' (idx + 1) else .auditVerify d' 0
  let sim' := s4.setSender sender otId next
  let track' :=
      updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId))) sim sim' track
  have hNeCA0 : [cSSlot (cap κ) κ otId j k] ≠ [a0Slot (cap κ) κ otId j k cBit] := fun h => by
    have h1 := (List.cons.inj h).1; unfold cSSlot a0Slot at h1
    have hlt : rotIdx κ j k cBit < 2 * numPairs κ := by simpa [numRots] using haudLt
    omega
  have hNeCA1 : [cSSlot (cap κ) κ otId j k] ≠ [a1Slot (cap κ) κ otId j k cBit] := fun h => by
    have h1 := (List.cons.inj h).1; unfold cSSlot a1Slot at h1
    have hlt : rotIdx κ j k cBit < 2 * numPairs κ := by simpa [numRots] using haudLt
    omega
  have hCSOp : (sim'.simHCom.hcom.bank sender).opened [cSSlot (cap κ) κ otId j k] = some cS := by
    simp only [sim', s4, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_self]
    rw [Function.update_of_ne hNeCA1, Function.update_of_ne hNeCA0, Function.update_self]
  have hD_j : idx / privRep κ = j := rfl
  have hD_k : idx % privRep κ = k := rfl
  have hTrSelf : (track' sender otId).sCS = tr1.sCS ∧
      (track' sender otId).sOpenedCoin = tr1.sOpenedCoin ∧
      (track' sender otId).sOpenedAlign = 1 ∧ (track' sender otId).sOpenedE = false ∧
      (track' sender otId).rCoinSent = (track1 sender otId).rCoinSent ∧
      (track' sender otId).rAudited = (track1 sender otId).rAudited ∧
      (track' sender otId).rAudSide = (track1 sender otId).rAudSide ∧
      (track' sender otId).rAudB = (track1 sender otId).rAudB ∧
      (track' sender otId).rOpenedDelta = (track1 sender otId).rOpenedDelta ∧
      (track' sender otId).rDelta = (track1 sender otId).rDelta ∧
      (track' sender otId).rAlign0 = (track1 sender otId).rAlign0 ∧
      (track' sender otId).rAlign1 = (track1 sender otId).rAlign1 ∧
      (track' sender otId).rOpenedD = (track1 sender otId).rOpenedD ∧
      (track' sender otId).rDBit = (track1 sender otId).rDBit := by
    simp only [track', track1, updateTrack, hs, not_false_eq_true, hot, and_self, ↓reduceIte,
      MidTrack.set, Function.update_self, updateTrackSenderStep, hph, hD_j, hD_k,
      hCSOp, Option.getD_some, tr1]
    split_ifs <;> exact ⟨rfl, rfl, hAl1, hEF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTrNe : ∀ s' ot',
      s' ≠ sender ∨ ot' ≠ otId → track' s' ot' = track1 s' ot' := fun s' ot' hne => by
    simp only [track', track1, updateTrack, hs, not_false_eq_true, hot, and_self, ↓reduceIte]
    rw [MidTrack.set_ne track sender s' otId ot' _ hne,
      MidTrack.set_ne track sender s' otId ot' _ hne]
  have hEffA : ∀ s' ot' r' b',
      effA C (cap κ) κ s' ot' sim' ideal (track' s' ot') (getSlotTape τ s' ot') r' b' =
        effA C (cap κ) κ s' ot' s3 ideal (track1 s' ot') (getSlotTape τ s' ot') r' b' := by
    intro s' ot' r' b'
    by_cases hEq : s' = sender ∧ ot' = otId
    · rcases hEq with ⟨rfl, rfl⟩
      rw [effA_eq_rawA_of_before_align (by omega) hTrSelf.2.2.2.1,
        effA_eq_rawA_of_before_align (by simp [track1, MidTrack.set, tr1, hAl1])
          (by simp [track1, MidTrack.set, tr1, hEF])]
      rfl
    · rw [hTrNe s' ot' (not_and_or.mp hEq)]
      refine effA_congr (sim₁ := sim') (sim₂ := s3) rfl (fun _ => ?_) (fun _ _ => rfl) rfl r' b'
      by_cases h1 : 1 - s' = sender
      · rw [h1]; simp [sim', s4, ComOTSimState.setSender, ComOTSimState.openSlot,
          ComOTSimState.setBank]
      · simp [sim', s4, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
          Function.update_of_ne h1]
  have hEffCS : ∀ s' ot' pIdx,
      effCS κ (track' s' ot') (getSlotTape τ s' ot') pIdx =
        effCS κ (track1 s' ot') (getSlotTape τ s' ot') pIdx := by
    intro s' ot' pIdx
    by_cases hEq : s' = sender ∧ ot' = otId
    · rcases hEq with ⟨rfl, rfl⟩
      unfold effCS; simp only [track1, MidTrack.set, Function.update_self, hTrSelf.1, hTrSelf.2.1]
    · rw [hTrNe s' ot' (not_and_or.mp hEq)]
  have hNeSing : ∀ {l : List ℕ} {x : ℕ}, l.all (· < cap κ) = true → cap κ ≤ x → l ≠ [x] := by
    intro l x hl hx heq; subst heq
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hl; omega
  have hOpenUser : ∀ l, l.all (· < cap κ) = true →
      (sim'.simHCom.hcom.bank sender).opened l = (s3.simHCom.hcom.bank sender).opened l := by
    intro l hl
    simp only [sim', s4, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_self]
    rw [Function.update_of_ne (hNeSing hl (by unfold a1Slot otBase; omega)),
      Function.update_of_ne (hNeSing hl (by unfold a0Slot otBase; omega)),
      Function.update_of_ne (hNeSing hl (by unfold cSSlot otBase; omega))]
  have hOpenPhase := realOf_sender_open_phase (sim := s3) (sim' := sim') (ideal := ideal)
    (ideal' := ideal) (track := track1) (track' := track') hs rfl rfl
    (fun s' ot' hne => setSender_ne s4 sender s' otId ot' next hne) rfl
    (fun q hq => by simp [sim', s4, ComOTSimState.setSender, ComOTSimState.openSlot,
      ComOTSimState.setBank, Function.update_of_ne hq])
    (by simp [sim', s4, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank])
    rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) hTrNe
    ⟨hTrSelf.2.2.2.2.1, hTrSelf.2.2.2.2.2.1, hTrSelf.2.2.2.2.2.2.1, hTrSelf.2.2.2.2.2.2.2.1,
      hTrSelf.2.2.2.2.2.2.2.2.1, hTrSelf.2.2.2.2.2.2.2.2.2.1, hTrSelf.2.2.2.2.2.2.2.2.2.2.1,
      hTrSelf.2.2.2.2.2.2.2.2.2.2.2.1, hTrSelf.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hTrSelf.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    hOpenUser τ τ hEffA hEffCS (fun _ _ => ⟨rfl, rfl⟩)
  rw [hOpenPhase]; dsimp only [stepReal]
  have hPhS3 : (realOf C (cap κ) (otCap κ) κ s3 ideal track1 τ).hyb.senderPhase sender otId =
      .coinOpen (realSenderData C (cap κ) κ sender otId s3 ideal (track1 sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) idx := by
    simp [realOf, realSenderPhase, hs, h3S, hph]
  have hDataEq : realSenderData C (cap κ) κ sender otId sim' ideal (track' sender otId)
      (getSlotTape τ sender otId) d' (numRots κ) (numPairs κ) =
      realSenderData C (cap κ) κ sender otId s3 ideal (track1 sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ) := by
    unfold realSenderData; dsimp only [d']; congr 1
    · funext r'; split_ifs <;> [exact hEffA ..; rfl]
    · funext r'; split_ifs <;> [exact hEffA ..; rfl]
    · funext p'; split_ifs <;> [exact hEffCS ..; rfl]
  have hNewPh : realSenderPhase C (cap κ) κ sender otId sim' ideal (track' sender otId)
      (getSlotTape τ sender otId) =
      match (realOf C (cap κ) (otCap κ) κ s3 ideal track1 τ).hyb.senderPhase sender otId with
      | .coinOpen rd _ =>
        if idx + 1 < numPairs κ then SenderOTPhase.coinOpen rd (idx + 1) else .auditVerify rd 0
      | ph => ph := by
    rw [hPhS3]; simp only [realSenderPhase, hs, ↓reduceIte, sim', ComOTSimState.setSender,
      Function.update_self, next]
    by_cases hNext : idx + 1 < numPairs κ
    · simp only [hNext, ↓reduceIte]; exact congrArg (fun x => SenderOTPhase.coinOpen x _) hDataEq
    · simp only [hNext, ↓reduceIte]; exact congrArg (fun x => SenderOTPhase.auditVerify x 0) hDataEq
  have hNewOp : (fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank sender).opened l
      else (sim'.simHCom.hcom.bank sender).opened l) =
      Function.update (Function.update (Function.update
        ((realOf C (cap κ) (otCap κ) κ s3 ideal track1 τ).hcom.hcom.bank sender).opened
        [cSSlot (cap κ) κ otId j k] (some cS))
        [a0Slot (cap κ) κ otId j k cBit] (some a0))
        [a1Slot (cap κ) κ otId j k cBit] (some a1) := by
    funext l; dsimp only [realOf]; unfold realBank; simp only [hs, ↓reduceIte]
    by_cases hl : l.all (· < cap κ) = true
    · simp only [hl, ↓reduceIte]
      rw [Function.update_of_ne (hNeSing hl (by unfold a1Slot otBase; omega)),
        Function.update_of_ne (hNeSing hl (by unfold a0Slot otBase; omega)),
        Function.update_of_ne (hNeSing hl (by unfold cSSlot otBase; omega))]
      simp [hl]
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, sim', s4, ComOTSimState.setSender,
        ComOTSimState.openSlot, ComOTSimState.setBank, Function.update_self]
      by_cases h1 : l = [a1Slot (cap κ) κ otId j k cBit]
      · subst h1; update_simp
      · by_cases h0 : l = [a0Slot (cap κ) κ otId j k cBit]
        · subst h0; update_simp
        · by_cases hc : l = [cSSlot (cap κ) κ otId j k]
          · subst hc; update_simp
          · update_simp
  rw [hNewPh, hNewOp]

end Cslib.Crypto.Protocols.UC
