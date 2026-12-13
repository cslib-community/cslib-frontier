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
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSenderBase
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Base
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Party
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderBase
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderMid
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderDet
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): `openAlign`, `deliverD`, and Sender Master

Proves exact `0`-error single-step `midKernel` intertwining for the two pivot-solving honest-sender
phases (`openAlign` and `deliverD`), and assembles the top-level outer sender intertwining theorems
(`midKernel_step_senderStep`, `midKernel_step_deliverCoinR`, `midKernel_step_deliverD`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Shared pivot-existence, block-XOR, and corrupt-receiver `ideal` frame helpers -/

private theorem pivOf_some_and_none {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId j : ℕ} (hot : otId < otCap κ) (hj : j < majWidth κ)
    (hStage : 8 ≤ (sim.simSender sender otId).stage ∧ sim.simSender sender otId ≠ .aborted)
    (hCAll : (track sender otId).sOpenedCoin = numPairs κ)
    {d : SimSenderData} (hd : (sim.simSender sender otId).data? = some d) :
    ∃ kp < privRep κ,
      pivOf C sender (track sender otId) j = some kp ∧
      ∀ branch : Bool,
        (if (1 - sender) ∈ C then
          branch == !((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
         else true) = true →
        sim.simABits sender otId (rotIdx κ j kp (trSurv κ (track sender otId) j kp))
            ((track sender otId).sDelta (pairIdx κ j kp) ^^ branch) = none := by
  have hS := hInv.senderSlot sender hs otId hot
  by_cases hrC : (1 - sender) ∈ C
  · have hNoEsc := hS.noEscapeRecv hrC
    have hNF := hS.corruptRecvNoFailAfterAudit hrC (by omega) hStage.2
    have hMiss : missingPivot κ (track sender otId) = false := by
      unfold escapeRecv at hNoEsc
      rw [hNF, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at hNoEsc
      exact hNoEsc.2
    have hRem0 : remFlip κ (track sender otId) j = 0 := by
      unfold remFlip; rw [hCAll]; unfold numPairs
      have hle : (j + 1) * privRep κ ≤ majWidth κ * privRep κ :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hPivSome : ((track sender otId).pivot j).isSome = true := by
      unfold missingPivot at hMiss
      cases hP : (track sender otId).pivot j with
      | some _ => rfl
      | none =>
        exfalso
        have hTrue : ((List.range (majWidth κ)).any fun j' =>
            decide (remFlip κ (track sender otId) j' = 0) &&
              ((track sender otId).pivot j').isNone) = true :=
          List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, by simp [hRem0, hP]⟩
        rw [hTrue] at hMiss; cases hMiss
    obtain ⟨kp, hkpEq⟩ := Option.isSome_iff_exists.mp hPivSome
    obtain ⟨hkp, _, hSafe⟩ := hS.pivotValid hrC j hj kp hkpEq
    refine ⟨kp, hkp, by simp [pivOf, hrC, hkpEq], fun branch hbr => ?_⟩
    simp only [hrC, ↓reduceIte, beq_iff_eq] at hbr
    have hT := (hS.trackDataMatch d hd).2.2.1 (pairIdx κ j kp) (by
      cases hph : sim.simSender sender otId with
      | waitDelta _ _ => simp [hph, SimSenderPhase.stage] at hStage
      | _ =>
        rw [hph] at hStage
        exact ⟨hStage.1, pairIdx_lt hj hkp⟩)
    have hOp := hT.2
    dsimp only [decodePair] at hOp
    have hD1 : pairIdx κ j kp / privRep κ = j := congrArg Prod.fst (decodePair_pairIdx hkp)
    have hD2 : pairIdx κ j kp % privRep κ = kp := congrArg Prod.snd (decodePair_pairIdx hkp)
    rw [hD1, hD2] at hOp
    have hXor := ((hInv.bankRel (1 - sender)).corruptOpenedXor hrC _ _ hOp).2
    simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hXor
    have hBetaNe : ((track sender otId).sDelta (pairIdx κ j kp) ^^ branch) ≠
        ((sim.simHCom.hcom.bank (1 - sender)).bits
          (bSlot (cap κ) κ otId j kp (trSurv κ (track sender otId) j kp))).getD false := by
      rw [hXor, hbr]
      generalize ((sim.simHCom.hcom.bank (1 - sender)).bits
        (bSlot (cap κ) κ otId j kp (trSurv κ (track sender otId) j kp))).getD false = bB
      generalize ((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false = bU
      cases bB <;> cases bU <;> decide
    cases hAB : sim.simABits sender otId (rotIdx κ j kp (trSurv κ (track sender otId) j kp))
        ((track sender otId).sDelta (pairIdx κ j kp) ^^ branch) with
    | none => rfl
    | some v =>
      exfalso
      have hKn := hInv.fotRel.simABitsKnown sender hs otId hot j hj kp hkp
        (trSurv κ (track sender otId) j kp)
        ((track sender otId).sDelta (pairIdx κ j kp) ^^ branch) (by simp [hAB])
      rcases hKn with ⟨_, _, hRC⟩ | ⟨_, hSide | ⟨_, _, hB⟩⟩
      · simp only [recvSideSafe, beq_iff_eq, hRC, Option.some.injEq] at hSafe
        exact hBetaNe hSafe
      · unfold trSurv at hSide
        generalize (track sender otId).sCS (pairIdx κ j kp) = x at hSide
        generalize (track sender otId).sCR (pairIdx κ j kp) = y at hSide
        cases x <;> cases y <;> simp_all
      · exact hBetaNe hB
  · refine ⟨0, privRep_pos κ, by simp [pivOf, hrC], fun branch _ => ?_⟩
    cases hAB : sim.simABits sender otId (rotIdx κ j 0 (trSurv κ (track sender otId) j 0))
        ((track sender otId).sDelta (pairIdx κ j 0) ^^ branch) with
    | none => rfl
    | some v =>
      exfalso
      have hKn := hInv.fotRel.simABitsKnown sender hs otId hot j hj 0 (privRep_pos κ)
        (trSurv κ (track sender otId) j 0)
        ((track sender otId).sDelta (pairIdx κ j 0) ^^ branch) (by rw [hAB]; rfl)
      rcases hKn with ⟨hC, _, _⟩ | ⟨_, hSide | ⟨hC, _, _⟩⟩
      · exact hrC hC
      · unfold trSurv at hSide
        generalize (track sender otId).sCS (pairIdx κ j 0) = x at hSide
        generalize (track sender otId).sCR (pairIdx κ j 0) = y at hSide
        cases x <;> cases y <;> simp_all
      · exact hrC hC

private theorem senderBlockA_real_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId j : ℕ} (hot : otId < otCap κ) (hj : j < majWidth κ)
    {d : SimSenderData} (hd : (sim.simSender sender otId).data? = some d)
    (hStage : 8 ≤ (sim.simSender sender otId).stage)
    (hCAll : (track sender otId).sOpenedCoin = numPairs κ)
    (branch : Bool) (τ : FullTape (otCap κ) κ) :
    let rd := realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
    senderBlockA κ rd branch j =
      xorRange (fun k => effA C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) (rotIdx κ j k (trSurv κ (track sender otId) j k))
        ((track sender otId).sDelta (pairIdx κ j k) ^^ branch)) (privRep κ) := by
  intro rd
  have hS := hInv.senderSlot sender hs otId hot
  have hT := hS.trackDataMatch d hd
  have hDelta : ∀ k < privRep κ,
      d.deltaBits (pairIdx κ j k) = (track sender otId).sDelta (pairIdx κ j k) :=
    fun k hk => (hT.2.2.1 (pairIdx κ j k) (by
      cases hph : sim.simSender sender otId with
      | waitDelta _ _ => simp [hph, SimSenderPhase.stage] at hStage
      | _ => rw [hph] at hStage; exact ⟨hStage, pairIdx_lt hj hk⟩)).1
  have hCR : ∀ k < privRep κ, d.cRBits (pairIdx κ j k) = (track sender otId).sCR (pairIdx κ j k) :=
    fun k hk => hT.2.1 (pairIdx κ j k) (by
      cases hph : sim.simSender sender otId with
      | waitCoinR _ _ => simp [hph, SimSenderPhase.stage] at hStage
      | _ => rw [hph] at hStage; exact ⟨by omega, pairIdx_lt hj hk⟩)
  unfold senderBlockA
  refine xorRange_congr fun k hk => ?_
  have hp := pairIdx_lt hj hk
  have hSurv : survSide κ rd.cSBits rd.cRBits j k = trSurv κ (track sender otId) j k := by
    simp [survSide, trSurv, rd, realSenderData, hp, effCS, hCAll, hCR k hk]
  have hrot := rotIdx_lt hj hk (trSurv κ (track sender otId) j k)
  rw [hSurv]
  simp only [rd, realSenderData, hDelta k hk, hrot, ↓reduceIte]
  cases ((track sender otId).sDelta (pairIdx κ j k) ^^ branch) <;> rfl

private theorem realBank_blockASlots_xor {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId j : ℕ} (hot : otId < otCap κ) (hj : j < majWidth κ)
    {d : SimSenderData} (_hd : (sim.simSender sender otId).data? = some d)
    (hStage : 8 ≤ (sim.simSender sender otId).stage) (hNeAb : sim.simSender sender otId ≠ .aborted)
    (_hCAll : (track sender otId).sOpenedCoin = numPairs κ)
    (branch : Bool) (τ : FullTape (otCap κ) κ) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let rd := realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
    let l := blockASlots (cap κ) κ otId (survSide κ rd.cSBits rd.cRBits j)
      (fun k => rd.deltaBits (pairIdx κ j k)) branch j
    HComState.allCommitted (real.hcom.hcom.bank sender) l = true ∧
      xorBits (real.hcom.hcom.bank sender).bits l = senderBlockA κ rd branch j := by
  intro real rd l
  have hRotAll : senderRotLim κ (sim.simSender sender otId) = numRots κ := by
    cases hph : sim.simSender sender otId <;>
      simp [hph, SimSenderPhase.stage, senderRotLim] at hStage hNeAb ⊢
  have hSlotBit : ∀ k < privRep κ,
      let side := survSide κ rd.cSBits rd.cRBits j k
      let w := rd.deltaBits (pairIdx κ j k) ^^ branch
      (real.hcom.hcom.bank sender).bits (aSlot (cap κ) κ otId j k side w) =
        some (if w then rd.a1Bits (rotIdx κ j k side) else rd.a0Bits (rotIdx κ j k side)) := by
    intro k hk side w
    have hrot := rotIdx_lt hj hk side
    have hGe : cap κ ≤ aSlot (cap κ) κ otId j k side w := by
      cases w <;> unfold aSlot a0Slot a1Slot otBase <;> simp <;> omega
    have hOcc :
        ((sim.simHCom.hcom.bank sender).bits (aSlot (cap κ) κ otId j k side w)).isSome = true := by
      rw [honest_aSlot_isSome hInv hs hot hj hk hNeAb side w, hRotAll, decide_eq_true hrot]
    have hSc := effScratchBit_aSlot C (cap κ) (otCap κ) κ sim ideal track τ sender (otId := otId)
      hj hk side w
    simp only [real, realOf, realBank, hs, ↓reduceIte,
      show ¬(aSlot (cap κ) κ otId j k side w < cap κ) by omega,
      hOcc, hSc, Option.some.injEq]
    cases w <;> simp [rd, realSenderData, hrot]
  refine ⟨?_, ?_⟩
  · unfold HComState.allCommitted
    simp only [l, blockASlots, List.all_map, List.all_eq_true, List.mem_range]
    intro k hk
    simp [hSlotBit k hk]
  · unfold l blockASlots senderBlockA xorRange
    exact xorBits_map_eq_foldl _ _ _ (List.range (privRep κ)) fun k hk =>
      hSlotBit k (List.mem_range.mp hk)

private theorem corruptRecv_senderBlockA_eq_simBlockABranch {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ}
    {κ : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    (hrC : (1 - sender) ∈ C) {otId j : ℕ} (hot : otId < otCap κ) (hj : j < majWidth κ)
    {d : SimSenderData} (hd : (sim.simSender sender otId).data? = some d)
    (hStage : 8 ≤ (sim.simSender sender otId).stage)
    (hCAll : (track sender otId).sOpenedCoin = numPairs κ)
    (τ : FullTape (otCap κ) κ) :
    let uCom := ((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
    let rd := realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
    senderBlockA κ rd uCom j = simBlockABranch (cap κ) κ sender otId j d sim := by
  intro uCom rd
  have hS := hInv.senderSlot sender hs otId hot
  have hT := hS.trackDataMatch d hd
  rw [senderBlockA_real_eq hInv hs hot hj hd hStage hCAll uCom τ]
  unfold simBlockABranch
  refine xorRange_congr fun k hk => ?_
  have hp := pairIdx_lt hj hk
  have hcSEq : d.cSBits (pairIdx κ j k) = (track sender otId).sCS (pairIdx κ j k) :=
    hT.1 _ (hCAll ▸ hp)
  have hcREq : d.cRBits (pairIdx κ j k) = (track sender otId).sCR (pairIdx κ j k) :=
    hT.2.1 _ (by
      cases hph : sim.simSender sender otId with
      | waitCoinR _ _ => simp [hph, SimSenderPhase.stage] at hStage
      | _ =>
        rw [hph] at hStage
        exact ⟨by omega, hp⟩)
  have hSurv : trSurv κ (track sender otId) j k = survSide κ d.cSBits d.cRBits j k := by
    simp [trSurv, survSide, hcSEq, hcREq]
  have hOp := (hT.2.2.1 (pairIdx κ j k) (by
    cases hph : sim.simSender sender otId with
    | waitDelta _ _ => simp [hph, SimSenderPhase.stage] at hStage
    | _ =>
      rw [hph] at hStage
      exact ⟨hStage, hp⟩)).2
  dsimp only [decodePair] at hOp
  have hD1 : pairIdx κ j k / privRep κ = j := congrArg Prod.fst (decodePair_pairIdx hk)
  have hD2 : pairIdx κ j k % privRep κ = k := congrArg Prod.snd (decodePair_pairIdx hk)
  rw [hD1, hD2] at hOp
  have hXor := ((hInv.bankRel (1 - sender)).corruptOpenedXor hrC _ _ hOp).2
  simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hXor
  have hBeta : ((track sender otId).sDelta (pairIdx κ j k) ^^ uCom) =
      ((sim.simHCom.hcom.bank (1 - sender)).bits
        (bSlot (cap κ) κ otId j k (trSurv κ (track sender otId) j k))).getD false := by
    rw [hXor]
    dsimp only [uCom]
    generalize ((sim.simHCom.hcom.bank (1 - sender)).bits
      (bSlot (cap κ) κ otId j k (trSurv κ (track sender otId) j k))).getD false = bB
    generalize ((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false = bU
    cases bB <;> cases bU <;> rfl
  have hEffRaw : effA C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) (rotIdx κ j k (trSurv κ (track sender otId) j k))
      ((track sender otId).sDelta (pairIdx κ j k) ^^ uCom) =
      rawA sim κ sender otId (getSlotTape τ sender otId)
        (rotIdx κ j k (trSurv κ (track sender otId) j k))
        ((track sender otId).sDelta (pairIdx κ j k) ^^ uCom) := by
    unfold effA
    rw [decodeRot_rotIdx hk]
    dsimp only
    simp [hrC, uCom]
  rw [hEffRaw, hBeta]
  have hTrack := (hS.corruptRecvCoinOpenTrack hrC (pairIdx κ j k) (hCAll ▸ hp)).2.2.1
  rw [hD1, hD2] at hTrack
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hTrack
  have hRaw : rawA sim κ sender otId (getSlotTape τ sender otId)
      (rotIdx κ j k (trSurv κ (track sender otId) j k))
      (((sim.simHCom.hcom.bank (1 - sender)).bits
        (bSlot (cap κ) κ otId j k (trSurv κ (track sender otId) j k))).getD false) = v := by
    unfold rawA trSurv
    simp [hv]
  rw [hRaw, ← hSurv]
  simp [trSurv, hv]

private theorem realOf_ideal_corruptRecvOT_eq {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    {sender : Fin 2} (hrC : (1 - sender) ∈ C) {otId : ℕ}
    (hHCom : ideal'.hcomAnd = ideal.hcomAnd)
    (hSSub : ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub)
    (hOTNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → ideal'.otSlots s ot = ideal.otSlots s ot)
    (τ : FullTape oc κ) :
    realOf C c oc κ sim ideal' track τ = realOf C c oc κ sim ideal track τ := by
  have hChoice : ∀ s ot, (1 - s) ∉ C → idealChoiceBit s ot ideal' = idealChoiceBit s ot ideal := by
    intro s ot hrNC
    have hne : s ≠ sender := fun h => hrNC (h ▸ hrC)
    unfold idealChoiceBit
    rw [hHCom, hOTNe s ot (Or.inl hne)]
  have hU : ∀ s ot, (1 - s) ∉ C →
      effU s ot ideal' (track s ot) (getSlotTape τ s ot) =
        effU s ot ideal (track s ot) (getSlotTape τ s ot) := fun s ot hrNC => by
    unfold effU
    rw [hChoice s ot hrNC]
  have hB : ∀ s ot, (1 - s) ∉ C → ∀ r,
      effB C κ s ot ideal' (track s ot) (getSlotTape τ s ot) r =
        effB C κ s ot ideal (track s ot) (getSlotTape τ s ot) r := fun s ot hrNC r => by
    unfold effB
    dsimp only
    rw [hU s ot hrNC]
  have hTarg : ∀ s ot br,
      targetE s ot ideal' (track s ot) br = targetE s ot ideal (track s ot) br :=
    fun s ot br => by
      unfold targetE
      rw [hHCom, hSSub s ot]
  have hA : ∀ s ot r b,
      effA C c κ s ot sim ideal' (track s ot) (getSlotTape τ s ot) r b =
        effA C c κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r b := fun s ot r b => by
    unfold effA block0Val
    simp only [hTarg]
  have hY : ∀ s ot, (1 - s) ∉ C → ∀ r,
      effY C c κ s ot sim ideal' (track s ot) (getSlotTape τ s ot) r =
        effY C c κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r := fun s ot hrNC r => by
    unfold effY
    dsimp only
    rw [hB s ot hrNC r]
    split_ifs
    · rfl
    · exact hA ..
  have hZ : ∀ s ot, (1 - s) ∉ C →
      effZ C c κ s ot sim ideal' (track s ot) (getSlotTape τ s ot) =
        effZ C c κ s ot sim ideal (track s ot) (getSlotTape τ s ot) := fun s ot hrNC =>
    funext fun j => by
      unfold effZ effBlockY
      dsimp only
      by_cases hj : j < majWidth κ
      · simp only [hj, ↓reduceIte]
        rw [xorRange_congr fun k _ => hY s ot hrNC _, hU s ot hrNC]
      · simp only [hj, ↓reduceIte]
  refine realOf_ext (fun _ _ _ _ => by rw [hHCom]) (fun s _ ot => hSSub s ot)
    (fun s hrNC ot => by
      have hne : s ≠ sender := fun h => hrNC (h ▸ hrC)
      rw [hOTNe s ot (Or.inl hne)]) rfl
    (fun s ot => by
      unfold realSenderPhase
      by_cases hs : s ∈ C
      · simp [hs]
      · simp only [hs, ↓reduceIte, hSSub s ot]
        unfold realSenderData
        dsimp only
        simp only [hHCom, hA])
    (fun s ot => by
      unfold realRecvPhase
      by_cases hr : (1 - s) ∈ C
      · simp [hr]
      · have hne : s ≠ sender := fun h => hr (h ▸ hrC)
        simp only [hr, ↓reduceIte, hOTNe s ot (Or.inl hne),
          realRecvData, effWire, hB s ot hr, hY s ot hr, hU s ot hr, hZ s ot hr, hHCom])
    (fun p => by
      unfold realBank
      by_cases hp : p ∈ C
      · simp [hp]
      · simp only [hp, ↓reduceIte, hHCom, HComState.mk.injEq, true_and, and_true]
        funext id
        by_cases hid : id < c
        · simp [hid]
        · simp only [hid, ↓reduceIte]
          congr 2
          unfold effScratchBit effScratchOff
          dsimp only
          have h1p : (1 - (1 - p)) ∉ C := by rwa [fin2_sub_self]
          split_ifs
          · exact hA ..
          · rfl
          · exact hB (1 - p) _ h1p _
          · exact hY (1 - p) _ h1p _
          · exact hU (1 - p) _ h1p
          · exact congrFun (hZ (1 - p) _ h1p) _
          · unfold effWire
            rw [hZ (1 - p) _ h1p])
    (fun _ _ => by rw [hHCom])
    (fun dir sid => by
      unfold realFotEntry
      cases sim.simFOT dir sid with
      | none => rfl
      | some st =>
        simp only [Option.map_some, Option.some.injEq]
        by_cases hRng : (decide (sid.otId < oc) && decide (sid.block < majWidth κ) &&
            decide (sid.idx < privRep κ)) = true
        · simp only [hRng, ↓reduceIte]
          congr 1
          · by_cases hd : dir ∈ C <;> simp [hd, hA]
          · by_cases hr : (1 - dir) ∈ C
            · simp [hr]
            · simp [hr, hB dir sid.otId hr]
        · simp only [hRng, Bool.false_eq_true, ↓reduceIte])

/-! ### Shared pivot-solving lens, `rawA`, and `blockOthers` helpers -/

/-- Two-bit independent lens XOR-relabeling lemma (shared by honest-receiver `openAlign` and
`deliverD`). -/
private theorem uniform_bind_xor_set₂ {α β : Type} [Fintype α] [Nonempty α]
    (L0 L1 : BoolLens α) (M0 M1 : α → Bool)
    (hL1L0 : ∀ τ v, L1.get (L0.set τ v) = L1.get τ)
    (hM0_L0 : ∀ τ v, M0 (L0.set τ v) = M0 τ)
    (hM1_L0 : ∀ τ v, M1 (L0.set τ v) = M1 τ)
    (hM1_L1 : ∀ τ v, M1 (L1.set τ v) = M1 τ)
    (f : Bool → Bool → α → β) :
    (PMF.uniformOfFintype α).map (fun τ => f (L0.get τ ^^ M0 τ) (L1.get τ ^^ M1 τ) τ) =
      unifBool.eval.bind fun x0 => unifBool.eval.bind fun x1 =>
        (PMF.uniformOfFintype α).map fun τ =>
          f x0 x1 (L0.set (L1.set τ (x1 ^^ M1 τ)) (x0 ^^ M0 (L1.set τ (x1 ^^ M1 τ)))) := by
  rw [L0.uniform_bind_xor_set M0 hM0_L0 (fun x0 τ => f x0 (L1.get τ ^^ M1 τ) τ)]
  refine congrArg (unifBool.eval.bind ·) (funext fun x0 => ?_)
  have hEq : (fun τ => f x0 (L1.get (L0.set τ (x0 ^^ M0 τ)) ^^ M1 (L0.set τ (x0 ^^ M0 τ)))
      (L0.set τ (x0 ^^ M0 τ))) =
      (fun τ => f x0 (L1.get τ ^^ M1 τ) (L0.set τ (x0 ^^ M0 τ))) :=
    funext fun τ => by rw [hL1L0, hM1_L0]
  rw [hEq, L1.uniform_bind_xor_set M1 hM1_L1 (fun x1 τ => f x0 x1 (L0.set τ (x0 ^^ M0 τ)))]

private theorem rawA_lensA_self {oc κ : ℕ} {sim : ComOTSimState} {s : Fin 2}
    {ot : Fin oc} {r₁ : Fin (numRots κ)} {β : Bool}
    (hNone : sim.simABits s ot.val r₁.val β = none) (v : Bool) (τ : FullTape oc κ) :
    rawA sim κ s ot.val (getSlotTape ((lensA s ot r₁ β).set τ v) s ot.val) r₁.val β = v := by
  simp [rawA, hNone, r₁.isLt, lensA, getSlotTape, ot.isLt, updateSlotTape_self]

private theorem rawA_lensA2_ne {oc κ : ℕ} {sim : ComOTSimState} {s : Fin 2}
    {ot : Fin oc} {r₁ : Fin (numRots κ)} {r₂ : ℕ} {β₀ β₁ β₂ : Bool}
    (hne : r₂ ≠ r₁.val) (v₀ v₁ : Bool) (τ : FullTape oc κ) :
    rawA sim κ s ot.val
        (getSlotTape ((lensA s ot r₁ β₀).set ((lensA s ot r₁ β₁).set τ v₁) v₀) s ot.val) r₂ β₂ =
      rawA sim κ s ot.val (getSlotTape τ s ot.val) r₂ β₂ := by
  rw [rawA_lensA_ne (Or.inl hne), rawA_lensA_ne (Or.inl hne)]

private theorem rawA_lensA2_snd {oc κ : ℕ} {sim : ComOTSimState} {s : Fin 2}
    {ot : Fin oc} {r₁ : Fin (numRots κ)} {β₀ β₁ : Bool} (hβ : β₀ ≠ β₁)
    (hNone : sim.simABits s ot.val r₁.val β₁ = none) (v₀ v₁ : Bool) (τ : FullTape oc κ) :
    rawA sim κ s ot.val
        (getSlotTape ((lensA s ot r₁ β₀).set ((lensA s ot r₁ β₁).set τ v₁) v₀) s ot.val)
        r₁.val β₁ = v₁ := by
  rw [rawA_lensA_ne (Or.inr hβ.symm), rawA_lensA_self hNone]

private theorem rotIdx_ne_of_block_ne {κ j₁ j₂ k₁ k₂ : ℕ} {s₁ s₂ : Bool}
    (hk₁ : k₁ < privRep κ) (hk₂ : k₂ < privRep κ) (hj : j₁ ≠ j₂) :
    rotIdx κ j₁ k₁ s₁ ≠ rotIdx κ j₂ k₂ s₂ := fun h => by
  have h1 := congrArg (fun x => (decodeRot κ x).block) h
  rw [decodeRot_rotIdx hk₁, decodeRot_rotIdx hk₂] at h1
  exact hj h1

private theorem rotIdx_ne_of_idx_ne {κ j₁ j₂ k₁ k₂ : ℕ} {s₁ s₂ : Bool}
    (hk₁ : k₁ < privRep κ) (hk₂ : k₂ < privRep κ) (hk : k₁ ≠ k₂) :
    rotIdx κ j₁ k₁ s₁ ≠ rotIdx κ j₂ k₂ s₂ := fun h => by
  have h1 := congrArg (fun x => (decodeRot κ x).idx) h
  rw [decodeRot_rotIdx hk₁, decodeRot_rotIdx hk₂] at h1
  exact hk h1

private theorem blockOthers_congr_rawA {C : Finset (Fin 2)} {κ : ℕ} {sender : Fin 2}
    {otId j : ℕ} {sim₁ sim₂ : ComOTSimState} {tr₁ tr₂ : SlotTrack} {t₁ t₂ : SlotTape κ}
    {br : Bool} (hPiv : pivOf C sender tr₁ j = pivOf C sender tr₂ j)
    (hSurv : ∀ k < privRep κ, trSurv κ tr₁ j k = trSurv κ tr₂ j k)
    (hDelta : ∀ k < privRep κ, tr₁.sDelta (pairIdx κ j k) = tr₂.sDelta (pairIdx κ j k))
    (hRaw : ∀ k < privRep κ, pivOf C sender tr₂ j ≠ some k →
      rawA sim₁ κ sender otId t₁ (rotIdx κ j k (trSurv κ tr₂ j k))
          (tr₂.sDelta (pairIdx κ j k) ^^ br) =
        rawA sim₂ κ sender otId t₂ (rotIdx κ j k (trSurv κ tr₂ j k))
          (tr₂.sDelta (pairIdx κ j k) ^^ br)) :
    blockOthers C κ sender otId sim₁ tr₁ t₁ j br =
      blockOthers C κ sender otId sim₂ tr₂ t₂ j br := by
  unfold blockOthers
  refine xorRange_congr fun k hk => ?_
  rw [hPiv, hSurv k hk, hDelta k hk]
  split_ifs with hpk
  · rfl
  · exact hRaw k hk hpk

private theorem lensA_tape_props {oc κ : ℕ} {sender : Fin 2} {ot : Fin oc}
    {r₁ : Fin (numRots κ)} {β v : Bool} (τ : FullTape oc κ) :
    let τ' := (lensA sender ot r₁ β).set τ v
    (∀ s' ot', s' ≠ sender ∨ ot' ≠ ot.val → getSlotTape τ s' ot' = getSlotTape τ' s' ot') ∧
    ((getSlotTape τ sender ot.val).cS = (getSlotTape τ' sender ot.val).cS ∧
      (getSlotTape τ sender ot.val).b = (getSlotTape τ' sender ot.val).b ∧
      (getSlotTape τ sender ot.val).u = (getSlotTape τ' sender ot.val).u) :=
  ⟨fun _ _ hne => by dsimp only [lensA]; exact (getSlotTape_update_of_ne τ hne _).symm,
    by simp [lensA, getSlotTape, ot.isLt, updateSlotTape_self],
    by simp [lensA, getSlotTape, ot.isLt, updateSlotTape_self],
    by simp [lensA, getSlotTape, ot.isLt, updateSlotTape_self]⟩

private theorem lensA2_tape_props {oc κ : ℕ} {sender : Fin 2} {ot : Fin oc}
    {r₁ : Fin (numRots κ)} {β₀ β₁ v₀ v₁ : Bool} (τ : FullTape oc κ) :
    let τ' := (lensA sender ot r₁ β₀).set ((lensA sender ot r₁ β₁).set τ v₁) v₀
    (∀ s' ot', s' ≠ sender ∨ ot' ≠ ot.val → getSlotTape τ s' ot' = getSlotTape τ' s' ot') ∧
    ((getSlotTape τ sender ot.val).cS = (getSlotTape τ' sender ot.val).cS ∧
      (getSlotTape τ sender ot.val).b = (getSlotTape τ' sender ot.val).b ∧
      (getSlotTape τ sender ot.val).u = (getSlotTape τ' sender ot.val).u) := by
  have h1 := lensA_tape_props (sender := sender) (ot := ot) (r₁ := r₁) (β := β₁) (v := v₁) τ
  have h2 := lensA_tape_props (sender := sender) (ot := ot) (r₁ := r₁) (β := β₀) (v := v₀)
    ((lensA sender ot r₁ β₁).set τ v₁)
  exact ⟨fun s' ot' hne => (h1.1 s' ot' hne).trans (h2.1 s' ot' hne),
    h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

private theorem blockASlots_rdOf_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId j : ℕ} (hot : otId < otCap κ) (hj : j < majWidth κ)
    {d : SimSenderData} (hd : (sim.simSender sender otId).data? = some d)
    (hCAll : (track sender otId).sOpenedCoin = numPairs κ)
    (branch : Bool) (τ : FullTape (otCap κ) κ) :
    let rd := realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
    blockASlots (cap κ) κ otId (survSide κ rd.cSBits rd.cRBits j)
        (fun k => rd.deltaBits (pairIdx κ j k)) branch j =
      blockASlots (cap κ) κ otId (survSide κ d.cSBits d.cRBits j)
        (fun k => d.deltaBits (pairIdx κ j k)) branch j := by
  intro rd
  have hT0 := (hInv.senderSlot sender hs otId hot).trackDataMatch d hd
  unfold blockASlots
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hp := pairIdx_lt hj hk
  simp [survSide, rd, realSenderData, hp, effCS, hCAll, hT0.1 _ (hCAll ▸ hp)]

/-! ### Part 1: Pivot-solving `openAlign` -/

private def openAlignStepReal (c κ : ℕ) (sender : Fin 2) (otId j : ℕ) (d : SimSenderData)
    (d0 d1 : Bool) (real : RealFlatState) : RealFlatState :=
  let surv := survSide κ d.cSBits d.cRBits
  let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
  let nextPh := match real.hyb.senderPhase sender otId with
    | .openAlign rd _ =>
      let rd' : SenderOTData :=
        { rd with
          align0 := Function.update rd.align0 j d0
          align1 := Function.update rd.align1 j d1 }
      if j + 1 < majWidth κ then SenderOTPhase.openAlign rd' (j + 1) else .verifyZ rd' 0
    | ph => ph
  let b0 := real.hcom.hcom.bank sender
  let op' := Function.update (Function.update b0.opened
    (alignList c κ otId surv delta false j) (some d0))
    (alignList c κ otId surv delta true j) (some d1)
  { real with
    hyb := real.hyb.setSender sender otId nextPh
    hcom := { real.hcom with
      hcom := { bank := Function.update real.hcom.hcom.bank sender { b0 with opened := op' } } } }

private def openAlignSimOf (c κ : ℕ) (sender : Fin 2) (otId j : ℕ) (d : SimSenderData)
    (sim : ComOTSimState) (d0 d1 : Bool) : ComOTSimState :=
  let surv := survSide κ d.cSBits d.cRBits
  let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
  let s1 := (sim.openSlot sender (alignList c κ otId surv delta false j) d0).openSlot
    sender (alignList c κ otId surv delta true j) d1
  let d' : SimSenderData :=
    { d with align0 := Function.update d.align0 j d0, align1 := Function.update d.align1 j d1 }
  let next := if j + 1 < majWidth κ then SimSenderPhase.openAlign d' (j + 1) else .verifyZ d' 0
  s1.setSender sender otId next

private theorem openAlign_meta {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {j : ℕ}
    (hph : sim.simSender sender otId = .openAlign d j) :
    1 ≤ j ∧ j < majWidth κ ∧ j ≠ 0 ∧ (track sender otId).sOpenedCoin = numPairs κ ∧
    (track sender otId).sOpenedAlign = j ∧ (track sender otId).sOpenedE = false ∧
    (sim.simSender sender otId).data? = some d ∧
    (8 ≤ (sim.simSender sender otId).stage ∧ sim.simSender sender otId ≠ .aborted) := by
  have hS0 := hInv.senderSlot sender hs otId hot
  have hjB : 1 ≤ j ∧ j < majWidth κ := by simpa [hph] using hS0.idxBounds
  exact ⟨hjB.1, hjB.2, by omega, by simpa [hph] using hS0.sOpenedCoinEq,
    by simpa [hph] using hS0.sOpenedAlignEq, by simpa [hph] using hS0.sOpenedEEq,
    by simp [hph, SimSenderPhase.data?], by simp [hph, SimSenderPhase.stage]⟩

private theorem openAlign_track_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {track : MidTrack} {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {j : ℕ}
    (hph : sim.simSender sender otId = .openAlign d j) (d0 d1 : Bool) :
    updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim (openAlignSimOf (cap κ) κ sender otId j d sim d0 d1) track =
      track.set sender otId
        { track sender otId with
          sAlign0 := Function.update (track sender otId).sAlign0 j d0
          sAlign1 := Function.update (track sender otId).sAlign1 j d1
          sOpenedAlign := j + 1 } := by
  let surv := survSide κ d.cSBits d.cRBits
  let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
  have hAlignNe := alignList_ne_branch (cap κ) κ otId j surv delta
  have hOp0 : ((openAlignSimOf (cap κ) κ sender otId j d sim d0 d1).simHCom.hcom.bank sender).opened
      (alignList (cap κ) κ otId surv delta false j) = some d0 := by
    dsimp only [surv, delta] at hAlignNe ⊢
    simp only [openAlignSimOf, ComOTSimState.setSender, ComOTSimState.openSlot,
      ComOTSimState.setBank, Function.update_self, Function.update_of_ne hAlignNe]
  have hOp1 : ((openAlignSimOf (cap κ) κ sender otId j d sim d0 d1).simHCom.hcom.bank sender).opened
      (alignList (cap κ) κ otId surv delta true j) = some d1 := by
    dsimp only [surv, delta]
    simp [openAlignSimOf, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank]
  simp [updateTrack, hs, hot, updateTrackSenderStep, hph, surv, delta, hOp0, hOp1]

private theorem effA_eq_of_same_piv {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2} {otId : ℕ}
    {sim' sim : ComOTSimState} {ideal' ideal : ComOTState} {tr' tr : SlotTrack}
    {st' st : SlotTape κ} {r' : ℕ} {b' : Bool}
    (hTr : tr'.sCS = tr.sCS ∧ tr'.sCR = tr.sCR ∧ tr'.pivot = tr.pivot ∧ tr'.sDelta = tr.sDelta)
    (hBitsR : (sim'.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId) =
      (sim.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId))
    (hRaw : rawA sim' κ sender otId st' r' b' = rawA sim κ sender otId st r' b')
    (hPiv : ∀ {j k : ℕ} {side : Bool}, decodeRot κ r' = ⟨j, k, side⟩ →
      side = trSurv κ tr j k →
      pivOf C sender tr j = some k →
      ((1 - sender) ∈ C →
        (tr.sDelta (pairIdx κ j k) ^^ b') =
          !((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId)).getD false) →
      let br := tr.sDelta (pairIdx κ j k) ^^ b'
      (if j = 0 then
        if tr'.sOpenedE then
          targetE sender otId ideal' tr' br ^^ blockOthers C κ sender otId sim' tr' st' 0 br
        else rawA sim' κ sender otId st' r' b'
      else if j < tr'.sOpenedAlign then
        (if br then tr'.sAlign1 j else tr'.sAlign0 j) ^^
          block0Val C κ sender otId sim' ideal' tr' st' br ^^
          blockOthers C κ sender otId sim' tr' st' j br
      else rawA sim' κ sender otId st' r' b') =
      (if j = 0 then
        if tr.sOpenedE then
          targetE sender otId ideal tr br ^^ blockOthers C κ sender otId sim tr st 0 br
        else rawA sim κ sender otId st r' b'
      else if j < tr.sOpenedAlign then
        (if br then tr.sAlign1 j else tr.sAlign0 j) ^^
          block0Val C κ sender otId sim ideal tr st br ^^
          blockOthers C κ sender otId sim tr st j br
      else rawA sim κ sender otId st r' b')) :
    effA C c κ sender otId sim' ideal' tr' st' r' b' =
      effA C c κ sender otId sim ideal tr st r' b' := by
  unfold effA
  cases hD : decodeRot κ r' with
  | mk j k side =>
    dsimp only
    have hCondEq :
        (side == trSurv κ tr' j k && pivOf C sender tr' j == some k &&
          if (1 - sender) ∈ C then
            (tr'.sDelta (pairIdx κ j k) ^^ b') ==
              !((sim'.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId)).getD false
          else true) =
        (side == trSurv κ tr j k && pivOf C sender tr j == some k &&
          if (1 - sender) ∈ C then
            (tr.sDelta (pairIdx κ j k) ^^ b') ==
              !((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId)).getD false
          else true) := by
      simp only [trSurv, pivOf, hTr.1, hTr.2.1, hTr.2.2.1, hTr.2.2.2, hBitsR]
    rw [hCondEq]
    by_cases hC : (side == trSurv κ tr j k && pivOf C sender tr j == some k &&
        if (1 - sender) ∈ C then
          (tr.sDelta (pairIdx κ j k) ^^ b') ==
            !((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId)).getD false
        else true) = true
    · simp only [hC, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hC
      have hBrEq : (tr'.sDelta (pairIdx κ j k) ^^ b') = (tr.sDelta (pairIdx κ j k) ^^ b') := by
        rw [hTr.2.2.2]
      rw [hBrEq]
      exact hPiv hD hC.1.1 hC.1.2 fun hR => by simpa [hR] using hC.2
    · simp only [hC, Bool.false_eq_true, ↓reduceIte]
      exact hRaw

private theorem openAlign_leaf {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} (hs : sender ∉ C) {otId : ℕ} (hot : otId < otCap κ)
    {d : SimSenderData} {j : ℕ} (hph : sim.simSender sender otId = .openAlign d j)
    (d0 d1 : Bool) (τ₁ τ₂ : FullTape (otCap κ) κ)
    (hEffA : ∀ r' b',
      effA C (cap κ) κ sender otId (openAlignSimOf (cap κ) κ sender otId j d sim d0 d1) ideal
          (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId))) sim
            (openAlignSimOf (cap κ) κ sender otId j d sim d0 d1) track sender otId)
          (getSlotTape τ₁ sender otId) r' b' =
        effA C (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ₂ sender otId)
          r' b')
    (hTapeNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → getSlotTape τ₁ s' ot' = getSlotTape τ₂ s' ot')
    (hOther : (getSlotTape τ₁ sender otId).cS = (getSlotTape τ₂ sender otId).cS ∧
      (getSlotTape τ₁ sender otId).b = (getSlotTape τ₂ sender otId).b ∧
      (getSlotTape τ₁ sender otId).u = (getSlotTape τ₂ sender otId).u) :
    let sim' := openAlignSimOf (cap κ) κ sender otId j d sim d0 d1
    let track' := updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.senderStep sender otId))) sim sim' track
    openAlignStepReal (cap κ) κ sender otId j d d0 d1
        (realOf C (cap κ) (otCap κ) κ sim ideal track τ₂) =
      realOf C (cap κ) (otCap κ) κ sim' ideal track' τ₁ := by
  intro sim' track'
  let surv := survSide κ d.cSBits d.cRBits
  let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
  let ops : List (List ℕ × Bool) :=
    [(alignList (cap κ) κ otId surv delta false j, d0),
     (alignList (cap κ) κ otId surv delta true j, d1)]
  let d' : SimSenderData :=
    { d with align0 := Function.update d.align0 j d0, align1 := Function.update d.align1 j d1 }
  let next := if j + 1 < majWidth κ then SimSenderPhase.openAlign d' (j + 1) else .verifyZ d' 0
  have hTrEq : track' = track.set sender otId
      { track sender otId with
        sAlign0 := Function.update (track sender otId).sAlign0 j d0
        sAlign1 := Function.update (track sender otId).sAlign1 j d1
        sOpenedAlign := j + 1 } :=
    openAlign_track_eq (C := C) (cap := cap) (otCap := otCap) (track := track) hs hot hph d0 d1
  have hNU : ∀ p ∈ ops, p.1.all (· < cap κ) = false := by
    intro p hp
    simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact alignList_not_user ..
  have hEffCS : ∀ pIdx,
      effCS κ (track' sender otId) (getSlotTape τ₁ sender otId) pIdx =
        effCS κ (track sender otId) (getSlotTape τ₂ sender otId) pIdx := fun pIdx => by
    rw [hTrEq]
    simp [MidTrack.set, effCS, hOther.1]
  have hStep := realOf_sender_openSlots_step (C := C) (cap := cap) (otCap := otCap) (κ := κ)
    (sim := sim) (ideal := ideal) (ideal' := ideal) (track := track) (track' := track')
    hs ops next hNU rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun s' ot' hne => by
      rw [hTrEq]
      exact MidTrack.set_ne track sender s' otId ot' _ hne)
    (by
      rw [hTrEq]
      simp [MidTrack.set, SlotTrack.RecvSame])
    τ₁ τ₂ hEffA hEffCS hTapeNe ⟨hOther.2.1, hOther.2.2⟩
  rw [show sim' = (ops.foldl (fun s p => s.openSlot sender p.1 p.2) sim).setSender sender otId next
    from rfl, hStep]
  dsimp only [openAlignStepReal, ops, List.foldl]
  congr 1
  congr 1
  have hPhSim : (realOf C (cap κ) (otCap κ) κ sim ideal track τ₂).hyb.senderPhase sender otId =
      .openAlign (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ₂ sender otId) d (numRots κ) (numPairs κ)) j := by
    simp [realOf, realSenderPhase, hs, hph]
  have hDataEq : realSenderData C (cap κ) κ sender otId sim' ideal (track' sender otId)
      (getSlotTape τ₁ sender otId) d' (numRots κ) (numPairs κ) =
      { realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ₂ sender otId) d (numRots κ) (numPairs κ) with
        align0 := Function.update d.align0 j d0
        align1 := Function.update d.align1 j d1 } := by
    unfold realSenderData
    dsimp only [d']
    congr 1
    · exact funext fun r => by split_ifs <;> [exact hEffA r false; rfl]
    · exact funext fun r => by split_ifs <;> [exact hEffA r true; rfl]
    · exact funext fun p => by split_ifs <;> [exact hEffCS p; rfl]
  rw [hPhSim]
  simp only [realSenderPhase, hs, ↓reduceIte, ComOTSimState.setSender, Function.update_self]
  dsimp only [next]
  by_cases hNext : j + 1 < majWidth κ
  · simp only [hNext, ↓reduceIte]
    exact congrArg (SenderOTPhase.openAlign · (j + 1)) hDataEq.symm
  · simp only [hNext, ↓reduceIte]
    exact congrArg (SenderOTPhase.verifyZ · 0) hDataEq.symm

private theorem midKernel_senderStep_openAlign_corrupt {C : Finset (Fin 2)} {cap otCap : ℕ →
    ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {j : ℕ}
    (hph : sim.simSender sender otId = .openAlign d j)
    {kp : ℕ} (hkp : kp < privRep κ)
    (hPiv : pivOf C sender (track sender otId) j = some kp)
    (hNone : ∀ br, (if (1 - sender) ∈ C then
      br == !((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
      else true) = true →
      sim.simABits sender otId (rotIdx κ j kp (trSurv κ (track sender otId) j kp))
        ((track sender otId).sDelta (pairIdx κ j kp) ^^ br) = none)
    (hPivForm : ∀ (br : Bool) (_hbr : (if (1 - sender) ∈ C then
      br == !((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
        else true) = true)
      (τ : FullTape (otCap κ) κ),
      (senderBlockA κ (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) br j ^^
        senderBlockA κ (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) br 0) =
        ((lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩
            ⟨rotIdx κ j kp (trSurv κ (track sender otId) j kp),
              rotIdx_lt (by have hS0 := hInv.senderSlot sender hs otId hot; have :=
                hS0.idxBounds; rw [hph] at this; exact this.2) hkp _⟩
            ((track sender otId).sDelta (pairIdx κ j kp) ^^ br)).get τ ^^
          (blockOthers C κ sender otId sim (track sender otId) (getSlotTape τ sender otId) j br ^^
            block0Val C κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId)
              br)))
    (hMIndep : ∀ (br β' v : Bool) (τ : FullTape (otCap κ) κ),
      let M : Bool → FullTape (otCap κ) κ → Bool := fun br τ =>
        blockOthers C κ sender otId sim (track sender otId) (getSlotTape τ sender otId) j br ^^
        block0Val C κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) br
      M br ((lensA sender ⟨otId, hot⟩
          ⟨rotIdx κ j kp (trSurv κ (track sender otId) j kp),
            rotIdx_lt (by have hS0 := hInv.senderSlot sender hs otId hot; have :=
              hS0.idxBounds; rw [hph] at this; exact this.2) hkp _⟩
          β').set τ v) = M br τ)
    (hrC : (1 - sender) ∈ C) :
    let r := 1 - sender
    let rBank := sim.simHCom.hcom.bank r
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    let rdOf : FullTape (otCap κ) κ → SenderOTData := fun τ =>
      realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let (d0, d1) ← if r ∈ C then
          (do
            let u := (rBank.bits (uSlot (cap κ) κ otId)).getD false
            let du := simBlockABranch (cap κ) κ sender otId j d sim ^^
              simBlockABranch (cap κ) κ sender otId 0 d sim
            let dnu ← ProbOracleComp.sample unifBool
            pure (if u then (dnu, du) else (du, dnu)))
        else
          (do
            let x0 ← ProbOracleComp.sample unifBool
            let x1 ← ProbOracleComp.sample unifBool
            pure (x0, x1))
      let s1 := (sim.openSlot sender (alignList (cap κ) κ otId surv delta false j) d0).openSlot
        sender (alignList (cap κ) κ otId surv delta true j) d1
      let d' : SimSenderData :=
        { d with align0 := Function.update d.align0 j d0, align1 := Function.update d.align1 j d1 }
      let next := if j + 1 < majWidth κ then .openAlign d' (j + 1) else .verifyZ d' 0
      return (.ack, s1.setSender sender otId next)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (openAlignStepReal (cap κ) κ sender otId j d
          (senderBlockA κ (rdOf τ) false j ^^ senderBlockA κ (rdOf τ) false 0)
          (senderBlockA κ (rdOf τ) true j ^^ senderBlockA κ (rdOf τ) true 0)
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ)))) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro r rBank surv delta rdOf simComp
  have hS0 := hInv.senderSlot sender hs otId hot
  obtain ⟨_, hj, hj0, hCAll, hAlEq, hEF, hd, hStage⟩ := openAlign_meta hInv hs hot hph
  let pRot := rotIdx κ j kp (trSurv κ (track sender otId) j kp)
  have hpRotLt : pRot < numRots κ := rotIdx_lt hj hkp _
  let M : Bool → FullTape (otCap κ) κ → Bool := fun br τ =>
    blockOthers C κ sender otId sim (track sender otId) (getSlotTape τ sender otId) j br ^^
    block0Val C κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) br
  let uCom := (rBank.bits (uSlot (cap κ) κ otId)).getD false
  let du := simBlockABranch (cap κ) κ sender otId j d sim ^^
    simBlockABranch (cap κ) κ sender otId 0 d sim
  let L := lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨pRot, hpRotLt⟩
    ((track sender otId).sDelta (pairIdx κ j kp) ^^ !uCom)
  have hDuEq : ∀ τ, (senderBlockA κ (rdOf τ) uCom j ^^ senderBlockA κ (rdOf τ) uCom 0) = du :=
    fun τ => by
      rw [corruptRecv_senderBlockA_eq_simBlockABranch hInv hs hrC hot (j := j) hj hd hStage.1
        hCAll τ, corruptRecv_senderBlockA_eq_simBlockABranch hInv hs hrC hot (j := 0)
        (by unfold majWidth; omega) hd hStage.1 hCAll τ]
  have hDnuEq : ∀ τ, (senderBlockA κ (rdOf τ) (!uCom) j ^^ senderBlockA κ (rdOf τ) (!uCom) 0) =
      (L.get τ ^^ M (!uCom) τ) := fun τ =>
    hPivForm (!uCom) (by dsimp only [r, rBank, uCom]; simp [hrC]) τ
  have hPair : ∀ τ,
      (senderBlockA κ (rdOf τ) false j ^^ senderBlockA κ (rdOf τ) false 0,
       senderBlockA κ (rdOf τ) true j ^^ senderBlockA κ (rdOf τ) true 0) =
      (if uCom then (L.get τ ^^ M (!uCom) τ) else du,
       if uCom then du else (L.get τ ^^ M (!uCom) τ)) := fun τ => by
    have h1 := hDuEq τ
    have h2 := hDnuEq τ
    cases hu : uCom <;> simp [hu] at h1 h2 ⊢ <;> simp [h1, h2]
  dsimp only [simComp, r]
  simp only [hrC, ↓reduceIte]
  rw [ProbOracleComp.runWith_bind]
  simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
    PMF.bind_bind, PMF.pure_bind]
  erw [PMF.bind_pure_comp]
  have hStep0 : ∀ τ, openAlignStepReal (cap κ) κ sender otId j d
        (senderBlockA κ (rdOf τ) false j ^^ senderBlockA κ (rdOf τ) false 0)
        (senderBlockA κ (rdOf τ) true j ^^ senderBlockA κ (rdOf τ) true 0)
        (realOf C (cap κ) (otCap κ) κ sim ideal track τ) =
      openAlignStepReal (cap κ) κ sender otId j d
        (if uCom then (L.get τ ^^ M (!uCom) τ) else du)
        (if uCom then du else (L.get τ ^^ M (!uCom) τ))
        (realOf C (cap κ) (otCap κ) κ sim ideal track τ) := fun τ =>
    congrArg (fun p : Bool × Bool => openAlignStepReal (cap κ) κ sender otId j d p.1 p.2
      (realOf C (cap κ) (otCap κ) κ sim ideal track τ)) (hPair τ)
  simp_rw [hStep0]
  rw [L.uniform_bind_xor_set (M (!uCom)) (fun τ v => hMIndep (!uCom) _ v τ)
    (fun dnu τ => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (openAlignStepReal (cap κ) κ sender otId j d (if uCom then dnu else du)
        (if uCom then du else dnu) (realOf C (cap κ) (otCap κ) κ sim ideal track τ))))]
  refine congrArg (unifBool.eval.bind ·) (funext fun dnu =>
    congrArg (PMF.map · _) (funext fun τ =>
      congrArg (fun s => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C s)) ?_))
  let d0 := if uCom then dnu else du
  let d1 := if uCom then du else dnu
  have hIfPair : (if ((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
      = true then (dnu, simBlockABranch (cap κ) κ sender otId j d sim ^^
        simBlockABranch (cap κ) κ sender otId 0 d sim)
      else (simBlockABranch (cap κ) κ sender otId j d sim ^^
        simBlockABranch (cap κ) κ sender otId 0 d sim, dnu)) = (d0, d1) := by
    change (if uCom then (dnu, du) else (du, dnu)) = _
    dsimp only [d0, d1]
    cases uCom <;> rfl
  dsimp only [rBank, r]
  rw [hIfPair]
  let sim' := openAlignSimOf (cap κ) κ sender otId j d sim d0 d1
  let track' := updateTrack C (cap κ) (otCap κ) κ
    (.inr (.outer (.senderStep sender otId))) sim sim' track
  let τ₂ := L.set τ (dnu ^^ M (!uCom) τ)
  have hTP := lensA_tape_props (sender := sender) (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot, hpRotLt⟩)
    (β := (track sender otId).sDelta (pairIdx κ j kp) ^^ !uCom) (v := dnu ^^ M (!uCom) τ) τ
  refine openAlign_leaf hs hot hph d0 d1 τ τ₂ (fun r' b' => ?_) hTP.1 hTP.2
  change effA C (cap κ) κ sender otId sim' ideal (track' sender otId)
      (getSlotTape τ sender otId) r' b' =
    effA C (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ₂ sender otId) r' b'
  have hTrEq : track' = track.set sender otId
      { track sender otId with
        sAlign0 := Function.update (track sender otId).sAlign0 j d0
        sAlign1 := Function.update (track sender otId).sAlign1 j d1
        sOpenedAlign := j + 1 } :=
    openAlign_track_eq (C := C) (cap := cap) (otCap := otCap) (track := track) hs hot hph d0 d1
  have hrC' : (1 - sender) ∈ C := hrC
  have hBitsR : (sim'.simHCom.hcom.bank (1 - sender)).bits =
      (sim.simHCom.hcom.bank (1 - sender)).bits := by
    simp [sim', openAlignSimOf, ComOTSimState.setSender, ComOTSimState.openSlot,
      ComOTSimState.setBank, Function.update_of_ne (show 1 - sender ≠ sender by omega)]
  have hRawNe : ∀ r0 b0,
      ¬(r0 = pRot ∧ b0 = ((track sender otId).sDelta (pairIdx κ j kp) ^^ !uCom)) →
      rawA sim' κ sender otId (getSlotTape τ sender otId) r0 b0 =
        rawA sim κ sender otId (getSlotTape τ₂ sender otId) r0 b0 := fun r0 b0 hne => by
    change rawA sim κ sender otId (getSlotTape τ sender otId) r0 b0 =
      rawA sim κ sender otId (getSlotTape ((lensA sender ⟨otId, hot⟩ ⟨pRot, hpRotLt⟩ _).set τ _)
        sender otId) r0 b0
    exact (rawA_lensA_ne (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot, hpRotLt⟩)
      (not_and_or.mp hne) _ τ).symm
  by_cases hHit : r' = pRot ∧ b' = ((track sender otId).sDelta (pairIdx κ j kp) ^^ !uCom)
  · rcases hHit with ⟨rfl, rfl⟩
    unfold effA
    rw [decodeRot_rotIdx hkp]
    dsimp only
    have hBr : ((track sender otId).sDelta (pairIdx κ j kp) ^^
        ((track sender otId).sDelta (pairIdx κ j kp) ^^ !uCom)) = !uCom := by
      cases (track sender otId).sDelta (pairIdx κ j kp) <;> cases uCom <;> rfl
    have hAlVal : (if !uCom then d1 else d0) = dnu := by
      dsimp only [d0, d1]
      cases uCom <;> rfl
    have hPiv' : (track sender otId).pivot j = some kp := by simpa [pivOf, hrC'] using hPiv
    rw [hTrEq]
    simp only [MidTrack.set, Function.update_self, hBitsR, hBr, hrC',
      show ((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false = uCom
        from rfl,
      trSurv, beq_self_eq_true, hPiv', pivOf, Bool.and_self, ↓reduceIte, hj0, hAlEq,
      lt_self_iff_false, Nat.lt_succ_self, hAlVal]
    have hRawRHS : rawA sim κ sender otId (getSlotTape τ₂ sender otId) pRot
        ((track sender otId).sDelta (pairIdx κ j kp) ^^ !uCom) = (dnu ^^ M (!uCom) τ) := by
      dsimp only [τ₂, L]
      exact rawA_lensA_self (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot, hpRotLt⟩)
        (hNone (!uCom) (by dsimp only [r, rBank, uCom]; simp [hrC])) _ _
    rw [hRawRHS]
    change (dnu ^^ block0Val C κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) (!uCom) ^^
        blockOthers C κ sender otId sim (track sender otId) (getSlotTape τ sender otId) j (!uCom)) =
      (dnu ^^ (blockOthers C κ sender otId sim (track sender otId) (getSlotTape τ sender otId)
        j (!uCom) ^^ block0Val C κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) (!uCom)))
    cases dnu <;> cases block0Val C κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) (!uCom) <;>
      cases blockOthers C κ sender otId sim (track sender otId) (getSlotTape τ sender otId)
        j (!uCom) <;> rfl
  · rw [hTrEq]
    simp only [MidTrack.set, Function.update_self]
    refine effA_eq_of_same_piv ⟨rfl, rfl, rfl, rfl⟩ (by rw [hBitsR]) (hRawNe r' b' hHit)
      fun {j' k' side'} hD hS hP hBr => ?_
    by_cases hB0 : j' = 0
    · simp only [hB0, ↓reduceIte, hEF, Bool.false_eq_true]
      exact hRawNe r' b' hHit
    · simp only [hB0, ↓reduceIte, hAlEq]
      by_cases hLt : j' < j
      · simp only [hLt, show j' < j + 1 by omega, ↓reduceIte,
          Function.update_of_ne (show j' ≠ j by omega)]
        have h0Ne : ∀ k < privRep κ, ∀ side β,
            ¬(rotIdx κ 0 k side = pRot ∧
              β = ((track sender otId).sDelta (pairIdx κ j kp) ^^ !uCom)) :=
          fun k hk _ _ ⟨hEq, _⟩ => rotIdx_ne_of_block_ne hk hkp hj0.symm hEq
        have hB0Eq : ∀ br, block0Val C κ sender otId sim' ideal
            { track sender otId with
              sAlign0 := Function.update (track sender otId).sAlign0 j d0
              sAlign1 := Function.update (track sender otId).sAlign1 j d1
              sOpenedAlign := j + 1 } (getSlotTape τ sender otId) br =
            block0Val C κ sender otId sim ideal (track sender otId)
              (getSlotTape τ₂ sender otId) br := fun br => by
          unfold block0Val
          simp only [hEF, Bool.false_eq_true, ↓reduceIte, pivOf, hrC']
          congr 1
          · cases hP0 : (track sender otId).pivot 0 with
            | none => rfl
            | some k0 =>
              exact hRawNe _ _ (h0Ne k0
                (hS0.pivotValid hrC 0 (by unfold majWidth; omega) k0 hP0).1 _ _)
          · exact blockOthers_congr_rawA rfl (fun _ _ => rfl) (fun _ _ => rfl)
              fun k hk _ => hRawNe _ _ (h0Ne k hk _ _)
        have hOthEq : ∀ br, blockOthers C κ sender otId sim'
            { track sender otId with
              sAlign0 := Function.update (track sender otId).sAlign0 j d0
              sAlign1 := Function.update (track sender otId).sAlign1 j d1
              sOpenedAlign := j + 1 } (getSlotTape τ sender otId) j' br =
            blockOthers C κ sender otId sim (track sender otId)
              (getSlotTape τ₂ sender otId) j' br := fun br =>
          blockOthers_congr_rawA rfl (fun _ _ => rfl) (fun _ _ => rfl) fun k hk _ =>
            hRawNe _ _ fun ⟨hEq, _⟩ => rotIdx_ne_of_block_ne hk hkp (by omega) hEq
        rw [hB0Eq, hOthEq]
      · have hNeEq : j' ≠ j := fun hEqJ => by
          rw [hEqJ, hPiv, Option.some.injEq] at hP
          have hR0 : r' = pRot := by
            rw [← rotIdx_decodeRot κ r', hD]
            dsimp only [pRot]
            rw [hS, hEqJ, ← hP]
          have hBr' := hBr hrC'
          rw [hEqJ, ← hP] at hBr'
          change ((track sender otId).sDelta (pairIdx κ j kp) ^^ b') = !uCom at hBr'
          exact hHit ⟨hR0, by
            revert hBr'
            cases (track sender otId).sDelta (pairIdx κ j kp) <;> cases b' <;> cases uCom <;>
              decide⟩
        simp only [hLt, show ¬(j' < j + 1) by omega, ↓reduceIte]
        exact hRawNe r' b' hHit

private theorem midKernel_senderStep_openAlign_honest {C : Finset (Fin 2)} {cap otCap : ℕ →
    ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {j : ℕ}
    (hph : sim.simSender sender otId = .openAlign d j)
    {kp : ℕ} (hkp : kp < privRep κ)
    (hPiv : pivOf C sender (track sender otId) j = some kp)
    (hNone : ∀ br, (if (1 - sender) ∈ C then
      br == !((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
      else true) = true →
      sim.simABits sender otId (rotIdx κ j kp (trSurv κ (track sender otId) j kp))
        ((track sender otId).sDelta (pairIdx κ j kp) ^^ br) = none)
    (hPivForm : ∀ (br : Bool) (_hbr : (if (1 - sender) ∈ C then
      br == !((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
        else true) = true)
      (τ : FullTape (otCap κ) κ),
      (senderBlockA κ (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) br j ^^
        senderBlockA κ (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) br 0) =
        ((lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩
            ⟨rotIdx κ j kp (trSurv κ (track sender otId) j kp),
              rotIdx_lt (by have hS0 := hInv.senderSlot sender hs otId hot; have :=
                hS0.idxBounds; rw [hph] at this; exact this.2) hkp _⟩
            ((track sender otId).sDelta (pairIdx κ j kp) ^^ br)).get τ ^^
          (blockOthers C κ sender otId sim (track sender otId) (getSlotTape τ sender otId) j br ^^
            block0Val C κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId)
              br)))
    (hMIndep : ∀ (br β' v : Bool) (τ : FullTape (otCap κ) κ),
      let M : Bool → FullTape (otCap κ) κ → Bool := fun br τ =>
        blockOthers C κ sender otId sim (track sender otId) (getSlotTape τ sender otId) j br ^^
        block0Val C κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) br
      M br ((lensA sender ⟨otId, hot⟩
          ⟨rotIdx κ j kp (trSurv κ (track sender otId) j kp),
            rotIdx_lt (by have hS0 := hInv.senderSlot sender hs otId hot; have :=
              hS0.idxBounds; rw [hph] at this; exact this.2) hkp _⟩
          β').set τ v) = M br τ)
    (hrC : (1 - sender) ∉ C) :
    let r := 1 - sender
    let rBank := sim.simHCom.hcom.bank r
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    let rdOf : FullTape (otCap κ) κ → SenderOTData := fun τ =>
      realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let (d0, d1) ← if r ∈ C then
          (do
            let u := (rBank.bits (uSlot (cap κ) κ otId)).getD false
            let du := simBlockABranch (cap κ) κ sender otId j d sim ^^
              simBlockABranch (cap κ) κ sender otId 0 d sim
            let dnu ← ProbOracleComp.sample unifBool
            pure (if u then (dnu, du) else (du, dnu)))
        else
          (do
            let x0 ← ProbOracleComp.sample unifBool
            let x1 ← ProbOracleComp.sample unifBool
            pure (x0, x1))
      let s1 := (sim.openSlot sender (alignList (cap κ) κ otId surv delta false j) d0).openSlot
        sender (alignList (cap κ) κ otId surv delta true j) d1
      let d' : SimSenderData :=
        { d with align0 := Function.update d.align0 j d0, align1 := Function.update d.align1 j d1 }
      let next := if j + 1 < majWidth κ then .openAlign d' (j + 1) else .verifyZ d' 0
      return (.ack, s1.setSender sender otId next)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (openAlignStepReal (cap κ) κ sender otId j d
          (senderBlockA κ (rdOf τ) false j ^^ senderBlockA κ (rdOf τ) false 0)
          (senderBlockA κ (rdOf τ) true j ^^ senderBlockA κ (rdOf τ) true 0)
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ)))) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro r rBank surv delta rdOf simComp
  obtain ⟨_, hj, hj0, hCAll, hAlEq, hEF, hd, hStage⟩ := openAlign_meta hInv hs hot hph
  let pRot := rotIdx κ j kp (trSurv κ (track sender otId) j kp)
  have hpRotLt : pRot < numRots κ := rotIdx_lt hj hkp _
  let M : Bool → FullTape (otCap κ) κ → Bool := fun br τ =>
    blockOthers C κ sender otId sim (track sender otId) (getSlotTape τ sender otId) j br ^^
    block0Val C κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) br
  have hkp0 : kp = 0 := by simpa [pivOf, hrC] using hPiv.symm
  let β0 := (track sender otId).sDelta (pairIdx κ j kp) ^^ false
  let β1 := (track sender otId).sDelta (pairIdx κ j kp) ^^ true
  have hβNe : β0 ≠ β1 := by
    dsimp only [β0, β1]
    cases (track sender otId).sDelta (pairIdx κ j kp) <;> decide
  let L0 := lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨pRot, hpRotLt⟩ β0
  let L1 := lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨pRot, hpRotLt⟩ β1
  have hRhs : (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind
      (fun ((rOut, s'), id') =>
        let tr' := updateTrack C (cap κ) (otCap κ) κ
          (.inr (.outer (.senderStep sender otId))) sim s' track
        (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ))) =
      unifBool.eval.bind fun d0 => unifBool.eval.bind fun d1 =>
        let sim' := openAlignSimOf (cap κ) κ sender otId j d sim d0 d1
        let tr' := updateTrack C (cap κ) (otCap κ) κ
          (.inr (.outer (.senderStep sender otId))) sim sim' track
        (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal tr' τ)) := by
    dsimp only [simComp, openAlignSimOf, r]
    simp only [hrC, ↓reduceIte]
    rw [ProbOracleComp.runWith_bind]
    simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
      PMF.bind_bind, PMF.pure_bind]
    rfl
  have hD0Eq : ∀ τ, (senderBlockA κ (rdOf τ) false j ^^ senderBlockA κ (rdOf τ) false 0) =
      (L0.get τ ^^ M false τ) := fun τ => hPivForm false (by simp [hrC]) τ
  have hD1Eq : ∀ τ, (senderBlockA κ (rdOf τ) true j ^^ senderBlockA κ (rdOf τ) true 0) =
      (L1.get τ ^^ M true τ) := fun τ => hPivForm true (by simp [hrC]) τ
  rw [hRhs]
  erw [PMF.bind_pure_comp]
  simp_rw [hD0Eq, hD1Eq]
  rw [uniform_bind_xor_set₂ L0 L1 (M false) (M true)
    (fun τ v => by simp [L0, L1, lensA, updateSlotTape_self, Function.update_of_ne hβNe.symm])
    (fun τ v => hMIndep false _ v τ) (fun τ v => hMIndep true _ v τ)
    (fun τ v => hMIndep true _ v τ)
    (fun d0 d1 τ => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (openAlignStepReal (cap κ) κ sender otId j d d0 d1
        (realOf C (cap κ) (otCap κ) κ sim ideal track τ))))]
  refine congrArg (unifBool.eval.bind ·) (funext fun d0 =>
    congrArg (unifBool.eval.bind ·) (funext fun d1 =>
      congrArg (PMF.map · _) (funext fun τ =>
        congrArg (fun s => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C s)) ?_)))
  let τ₂ := L0.set (L1.set τ (d1 ^^ M true τ)) (d0 ^^ M false (L1.set τ (d1 ^^ M true τ)))
  have hM0Same : M false (L1.set τ (d1 ^^ M true τ)) = M false τ := hMIndep false _ _ τ
  let sim' := openAlignSimOf (cap κ) κ sender otId j d sim d0 d1
  let track' := updateTrack C (cap κ) (otCap κ) κ
    (.inr (.outer (.senderStep sender otId))) sim sim' track
  have hTP := lensA2_tape_props (sender := sender) (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot, hpRotLt⟩)
    (β₀ := β0) (β₁ := β1) (v₀ := d0 ^^ M false (L1.set τ (d1 ^^ M true τ)))
    (v₁ := d1 ^^ M true τ) τ
  refine openAlign_leaf hs hot hph d0 d1 τ τ₂ (fun r' b' => ?_) hTP.1 hTP.2
  change effA C (cap κ) κ sender otId sim' ideal (track' sender otId)
      (getSlotTape τ sender otId) r' b' =
    effA C (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ₂ sender otId) r' b'
  have hTrEq : track' = track.set sender otId
      { track sender otId with
        sAlign0 := Function.update (track sender otId).sAlign0 j d0
        sAlign1 := Function.update (track sender otId).sAlign1 j d1
        sOpenedAlign := j + 1 } :=
    openAlign_track_eq (C := C) (cap := cap) (otCap := otCap) (track := track) hs hot hph d0 d1
  have hrC' : (1 - sender) ∉ C := hrC
  have hRawOther : ∀ r0 b0, r0 ≠ pRot →
      rawA sim' κ sender otId (getSlotTape τ sender otId) r0 b0 =
        rawA sim κ sender otId (getSlotTape τ₂ sender otId) r0 b0 := fun r0 b0 hne =>
    (rawA_lensA2_ne (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot, hpRotLt⟩) hne _ _ τ).symm
  have hXor (a b c : Bool) : (a ^^ b ^^ c) = (a ^^ (c ^^ b)) := by
    cases a <;> cases b <;> cases c <;> rfl
  by_cases hHit : r' = pRot
  · subst hHit
    unfold effA
    rw [decodeRot_rotIdx hkp]
    dsimp only
    rw [hTrEq]
    simp only [MidTrack.set, Function.update_self, hrC', ↓reduceIte,
      hkp0, pivOf, trSurv, beq_self_eq_true, Bool.and_self, hj0, hAlEq, lt_self_iff_false,
      Nat.lt_succ_self]
    by_cases hb0 : b' = β0
    · subst hb0
      have hBr : ((track sender otId).sDelta (pairIdx κ j 0) ^^ β0) = false := by
        dsimp only [β0]
        rw [hkp0]
        cases (track sender otId).sDelta (pairIdx κ j 0) <;> rfl
      have hRaw0 : rawA sim κ sender otId (getSlotTape τ₂ sender otId) pRot β0 =
          (d0 ^^ M false τ) := by
        dsimp only [τ₂, L0, L1]
        rw [hM0Same]
        exact rawA_lensA_self (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot, hpRotLt⟩)
          (hNone false (by simp [hrC])) _ _
      rw [hBr, hRaw0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hXor d0 _ _
    · have hb1 : b' = β1 := by
        dsimp only [β0, β1] at hb0 ⊢
        revert hb0
        cases (track sender otId).sDelta (pairIdx κ j kp) <;> cases b' <;> decide
      subst hb1
      have hBr : ((track sender otId).sDelta (pairIdx κ j 0) ^^ β1) = true := by
        dsimp only [β1]
        rw [hkp0]
        cases (track sender otId).sDelta (pairIdx κ j 0) <;> rfl
      have hRaw1 : rawA sim κ sender otId (getSlotTape τ₂ sender otId) pRot β1 =
          (d1 ^^ M true τ) := by
        dsimp only [τ₂, L0, L1]
        exact rawA_lensA2_snd (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot, hpRotLt⟩)
          hβNe (hNone true (by simp [hrC])) _ _ _
      rw [hBr, hRaw1]
      simp only [↓reduceIte]
      exact hXor d1 _ _
  · rw [hTrEq]
    simp only [MidTrack.set, Function.update_self]
    refine effA_eq_of_same_piv ⟨rfl, rfl, rfl, rfl⟩
      (by simp [sim', openAlignSimOf, ComOTSimState.setSender, ComOTSimState.openSlot,
        ComOTSimState.setBank, Function.update_of_ne (show 1 - sender ≠ sender by omega)])
      (hRawOther r' b' hHit) fun {j' k' side'} hD hS hP _ => ?_
    by_cases hB0 : j' = 0
    · simp only [hB0, ↓reduceIte, hEF, Bool.false_eq_true]
      exact hRawOther r' b' hHit
    · simp only [hB0, ↓reduceIte, hAlEq]
      by_cases hLt : j' < j
      · simp only [hLt, show j' < j + 1 by omega, ↓reduceIte,
          Function.update_of_ne (show j' ≠ j by omega)]
        have hB0Eq : ∀ br, block0Val C κ sender otId sim' ideal
            { track sender otId with
              sAlign0 := Function.update (track sender otId).sAlign0 j d0
              sAlign1 := Function.update (track sender otId).sAlign1 j d1
              sOpenedAlign := j + 1 } (getSlotTape τ sender otId) br =
            block0Val C κ sender otId sim ideal (track sender otId)
              (getSlotTape τ₂ sender otId) br := fun br => by
          unfold block0Val
          simp only [hEF, Bool.false_eq_true, ↓reduceIte, pivOf, hrC']
          congr 1
          · exact hRawOther _ _ (rotIdx_ne_of_block_ne (privRep_pos κ) hkp hj0.symm)
          · exact blockOthers_congr_rawA rfl (fun _ _ => rfl) (fun _ _ => rfl)
              fun k hk _ => hRawOther _ _ (rotIdx_ne_of_block_ne hk hkp hj0.symm)
        have hOthEq : ∀ br, blockOthers C κ sender otId sim'
            { track sender otId with
              sAlign0 := Function.update (track sender otId).sAlign0 j d0
              sAlign1 := Function.update (track sender otId).sAlign1 j d1
              sOpenedAlign := j + 1 } (getSlotTape τ sender otId) j' br =
            blockOthers C κ sender otId sim (track sender otId)
              (getSlotTape τ₂ sender otId) j' br := fun br =>
          blockOthers_congr_rawA rfl (fun _ _ => rfl) (fun _ _ => rfl) fun k hk _ =>
            hRawOther _ _ (rotIdx_ne_of_block_ne hk hkp (by omega))
        rw [hB0Eq, hOthEq]
      · have hNeEq : j' ≠ j := fun hEqJ => by
          simp only [pivOf, hrC', ↓reduceIte, Option.some.injEq] at hP
          have hR0 : r' = pRot := by
            rw [← rotIdx_decodeRot κ r', hD]
            dsimp only [pRot]
            rw [hS, hEqJ, ← hP, hkp0]
          exact hHit hR0
        simp only [hLt, show ¬(j' < j + 1) by omega, ↓reduceIte]
        exact hRawOther r' b' hHit

private theorem midKernel_senderStep_openAlign {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {j : ℕ}
    (hph : sim.simSender sender otId = .openAlign d j) :
    let r := 1 - sender
    let rBank := sim.simHCom.hcom.bank r
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let (d0, d1) ← if r ∈ C then
          (do
            let u := (rBank.bits (uSlot (cap κ) κ otId)).getD false
            let du := simBlockABranch (cap κ) κ sender otId j d sim ^^
              simBlockABranch (cap κ) κ sender otId 0 d sim
            let dnu ← ProbOracleComp.sample unifBool
            pure (if u then (dnu, du) else (du, dnu)))
        else
          (do
            let x0 ← ProbOracleComp.sample unifBool
            let x1 ← ProbOracleComp.sample unifBool
            pure (x0, x1))
      let s1 := (sim.openSlot sender (alignList (cap κ) κ otId surv delta false j) d0).openSlot
        sender (alignList (cap κ) κ otId surv delta true j) d1
      let d' : SimSenderData :=
        { d with align0 := Function.update d.align0 j d0, align1 := Function.update d.align1 j d1 }
      let next := if j + 1 < majWidth κ then .openAlign d' (j + 1) else .verifyZ d' 0
      return (.ack, s1.setSender sender otId next)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro r rBank surv delta simComp
  obtain ⟨_, hj, hj0, hCAll, hAlEq, hEF, hd, hStage⟩ := openAlign_meta hInv hs hot hph
  obtain ⟨kp, hkp, hPiv, hNone⟩ := pivOf_some_and_none hInv hs hot hj hStage hCAll hd
  obtain ⟨k0, hk0, hPiv0, _⟩ :=
    pivOf_some_and_none hInv hs hot (j := 0) (by unfold majWidth; omega) hStage hCAll hd
  let pRot := rotIdx κ j kp (trSurv κ (track sender otId) j kp)
  have hpRotLt : pRot < numRots κ := rotIdx_lt hj hkp _
  let rdOf : FullTape (otCap κ) κ → SenderOTData := fun τ =>
    realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
  have hListEq : ∀ (τ : FullTape (otCap κ) κ) (branch : Bool),
      alignList (cap κ) κ otId (survSide κ (rdOf τ).cSBits (rdOf τ).cRBits)
        (fun j' k' => (rdOf τ).deltaBits (pairIdx κ j' k')) branch j =
      alignList (cap κ) κ otId surv delta branch j := fun τ branch => by
    unfold alignList
    rw [blockASlots_rdOf_eq hInv hs hot hj hd hCAll branch τ,
      blockASlots_rdOf_eq hInv hs hot (by unfold majWidth; omega) hd hCAll branch τ]
  have hRealPt : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let d0 := senderBlockA κ (rdOf τ) false j ^^ senderBlockA κ (rdOf τ) false 0
      let d1 := senderBlockA κ (rdOf τ) true j ^^ senderBlockA κ (rdOf τ) true 0
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (openAlignStepReal (cap κ) κ sender otId j d d0 d1 real)) := by
    intro τ real d0 d1
    have hPh : real.hyb.senderPhase sender otId = .openAlign (rdOf τ) j := by
      simp [real, realOf, realSenderPhase, hs, hph, rdOf]
    have hB0F := realBank_blockASlots_xor hInv hs hot (j := 0) (by unfold majWidth; omega)
      hd hStage.1 hStage.2 hCAll false τ
    have hB0T := realBank_blockASlots_xor hInv hs hot (j := 0) (by unfold majWidth; omega)
      hd hStage.1 hStage.2 hCAll true τ
    have hBjF := realBank_blockASlots_xor hInv hs hot (j := j) hj hd hStage.1 hStage.2 hCAll false τ
    have hBjT := realBank_blockASlots_xor hInv hs hot (j := j) hj hd hStage.1 hStage.2 hCAll true τ
    have hAllF : HComState.allCommitted (real.hcom.hcom.bank sender)
        (alignList (cap κ) κ otId surv delta false j) = true := by
      rw [← hListEq τ false]
      unfold alignList HComState.allCommitted
      rw [List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨hBjF.1, hB0F.1⟩
    have hAllT : HComState.allCommitted (real.hcom.hcom.bank sender)
        (alignList (cap κ) κ otId surv delta true j) = true := by
      rw [← hListEq τ true]
      unfold alignList HComState.allCommitted
      rw [List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨hBjT.1, hB0T.1⟩
    have hXorF : xorBits (real.hcom.hcom.bank sender).bits
        (alignList (cap κ) κ otId surv delta false j) = d0 := by
      rw [← hListEq τ false]
      unfold alignList
      rw [xorBits_append, hBjF.2, hB0F.2]
    have hXorT : xorBits (real.hcom.hcom.bank sender).bits
        (alignList (cap κ) κ otId surv delta true j) = d1 := by
      rw [← hListEq τ true]
      unfold alignList
      rw [xorBits_append, hBjT.2, hB0T.2]
    simp only [handleSenderStep, hPh, hListEq τ false, hListEq τ true, ProbOracleComp.runWith_bind,
      realSubOracle_qHCom hs, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    congr 1
    congr 1
    unfold HComState.allCommitted at hAllF hAllT
    dsimp only [openAlignStepReal, HComAndState.stepInput, HCom2State.stepInput,
      HComState.stepSender, HComState.allCommitted]
    simp only [hPh, Function.update_self, hAllF, hAllT, hXorF, hXorT, ↓reduceIte,
      Function.update_idem]
    rfl
  simp_rw [hRealPt]
  let M : Bool → FullTape (otCap κ) κ → Bool := fun br τ =>
    blockOthers C κ sender otId sim (track sender otId) (getSlotTape τ sender otId) j br ^^
    block0Val C κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) br
  have hPivForm : ∀ (br : Bool) (hbr : (if r ∈ C then
      br == !((sim.simHCom.hcom.bank r).bits (uSlot (cap κ) κ otId)).getD false else true) = true)
      (τ : FullTape (otCap κ) κ),
      (senderBlockA κ (rdOf τ) br j ^^ senderBlockA κ (rdOf τ) br 0) =
        ((lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨pRot, hpRotLt⟩
            ((track sender otId).sDelta (pairIdx κ j kp) ^^ br)).get τ ^^ M br τ) := by
    intro br hbr τ
    rw [senderBlockA_real_eq hInv hs hot (j := j) hj hd hStage.1 hCAll br τ,
      senderBlockA_real_eq hInv hs hot (j := 0) (by unfold majWidth; omega) hd hStage.1 hCAll br τ,
      effBlockA_pivot_eq (j := j) hj hkp hPiv hbr,
      effBlockA_pivot_eq (j := 0) (by unfold majWidth; omega) hk0 hPiv0 hbr]
    simp only [hj0, ↓reduceIte, hAlEq, lt_self_iff_false, M]
    have hRawL : rawA sim κ sender otId (getSlotTape τ sender otId) pRot
        ((track sender otId).sDelta (pairIdx κ j kp) ^^ br) =
        (lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨pRot, hpRotLt⟩
          ((track sender otId).sDelta (pairIdx κ j kp) ^^ br)).get τ := by
      simp [rawA, pRot, hNone br hbr, hpRotLt, lensA, getSlotTape, hot]
    rw [hRawL]
    exact Bool.xor_assoc ..
  have hMIndep : ∀ (br β' v : Bool) (τ : FullTape (otCap κ) κ),
      M br ((lensA sender ⟨otId, hot⟩ ⟨pRot, hpRotLt⟩ β').set τ v) = M br τ := by
    intro br β' v τ
    unfold M
    congr 1
    · exact blockOthers_congr_rawA rfl (fun _ _ => rfl) (fun _ _ => rfl) fun k hk hne =>
        rawA_lensA_ne (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot, hpRotLt⟩)
          (Or.inl (rotIdx_ne_of_idx_ne hk hkp fun h =>
            hne (hPiv.trans (congrArg some h.symm)))) v τ
    · unfold block0Val
      simp only [hEF, Bool.false_eq_true, ↓reduceIte, hPiv0]
      congr 1
      · exact rawA_lensA_ne (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot, hpRotLt⟩)
          (Or.inl (rotIdx_ne_of_block_ne hk0 hkp hj0.symm)) v τ
      · exact blockOthers_congr_rawA rfl (fun _ _ => rfl) (fun _ _ => rfl) fun k hk _ =>
          rawA_lensA_ne (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot, hpRotLt⟩)
            (Or.inl (rotIdx_ne_of_block_ne hk hkp hj0.symm)) v τ
  by_cases hrC : r ∈ C
  · exact midKernel_senderStep_openAlign_corrupt hInv hs hot hph hkp hPiv hNone hPivForm hMIndep hrC
  · exact midKernel_senderStep_openAlign_honest hInv hs hot hph hkp hPiv hNone hPivForm hMIndep hrC

/-! ### Part 2: Master `midKernel_step_senderStep` -/

/-- Exact `0`-error single-step `midKernel` intertwining on outer `senderStep` queries. -/
theorem midKernel_step_senderStep (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId : ℕ) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s) :
    (midKernel cap otCap κ C s).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle
            (.inr (.inr (.outer (.senderStep sender otId))))).run s₁)) =
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
          (.inr (.inr (.outer (.senderStep sender otId))))).run s)).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  refine midKernel_outer_party_dispatch (.senderStep sender otId) sender sender otId s hs
    (handleSenderStep (cap κ) κ sender otId) (simHandleSenderStep C (cap κ) (otCap κ) κ sender otId)
    (fun _ => rfl) (fun _ => rfl)
    (fun sim track hs => by simp [updateTrack, hs])
    fun sim ideal track hInv hs s1 hSyncRun hInv1 _ hAnnS _ => ?_
  simp only [simHandleSenderStep, ProbOracleComp.runWith_bind, hSyncRun, PMF.pure_bind]
  have hTrSync : ∀ s', updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.senderStep sender otId))) sim s' track =
      updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.senderStep sender otId))) s1 s' track := fun s' =>
    updateTrack_simSyncOT_eq hInv hSyncRun (.senderStep sender otId) (Or.inl rfl)
  simp_rw [hTrSync]
  have hHot : s1.simSender sender otId ≠ .idle → otId < otCap κ := fun hne => by
    by_contra hge
    rw [(hInv1.outOfRangeIdle sender otId (by omega)).1] at hne; exact hne rfl
  cases hph : s1.simSender sender otId with
  | rotSend d idx =>
    have hot := hHot (by simp [hph])
    have hTrNoop : ∀ s', updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) s1 s' track = track := fun s' => by
      simp [updateTrack, updateTrackSenderStep, hph, MidTrack.set_self_eq]
    simp_rw [hTrNoop]
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    exact midKernel_senderStep_rotSend hInv1 hs hot hph
  | waitRecvRot d idx =>
    exact midKernel_senderStep_waitRecvRot hInv1 hs (hHot (by simp [hph])) hph
  | coinCommit d idx =>
    have hot := hHot (by simp [hph])
    have hTrNoop : ∀ s', updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) s1 s' track = track := fun s' => by
      simp [updateTrack, updateTrackSenderStep, hph, MidTrack.set_self_eq]
    simp_rw [hTrNoop]
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    exact midKernel_senderStep_coinCommit hInv1 hs hot hph
  | coinOpen d idx =>
    exact midKernel_senderStep_coinOpen hInv1 hs (hHot (by simp [hph])) hph
  | auditVerify d idx =>
    exact midKernel_senderStep_auditVerify hInv1 hs (hHot (by simp [hph])) hph
  | waitDelta d idx =>
    exact midKernel_senderStep_waitDelta hInv1 hs (hHot (by simp [hph])) hph
  | openAlign d j =>
    exact midKernel_senderStep_openAlign hInv1 hs (hHot (by simp [hph])) hph
  | verifyZ d j =>
    exact midKernel_senderStep_verifyZ hInv1 hs (hHot (by simp [hph])) hph
  | verifyCirc d g =>
    exact midKernel_senderStep_verifyCirc hInv1 hs (hHot (by simp [hph])) hph
  | waitFinal d slotC e0 e1 =>
    exact midKernel_senderStep_waitFinal hInv1 hs (hHot (by simp [hph])) hph
  | idle =>
    have hSubNone : (ideal.otSlots sender otId).senderSub = none := by
      by_cases hot : otId < otCap κ
      · rw [← hAnnS hs hot]; exact (hInv1.senderSlot sender hs otId hot).idleIff.mp hph
      · rw [(hInv1.outOfRangeIdle sender otId (by omega)).2.2.2.2.1]
    refine senderStep_pure_pointwise (sim' := s1) (ideal' := ideal) (track' := track)
      (by simp [ProbOracleComp.runWith_pure])
      (by simp [updateTrack, updateTrackSenderStep, hph, MidTrack.set_self_eq]) fun τ => ?_
    simp [handleSenderStep, realOf, realSenderPhase, hs, hph, hSubNone,
      ProbOracleComp.runWith_pure]
  | waitCoinR _ _ | waitD _ | done _ _ | aborted =>
    refine senderStep_pure_pointwise (sim' := s1) (ideal' := ideal) (track' := track)
      (by simp [ProbOracleComp.runWith_pure])
      (by simp [updateTrack, updateTrackSenderStep, hph, MidTrack.set_self_eq]) fun τ => ?_
    simp [handleSenderStep, realOf, realSenderPhase, hs, hph, ProbOracleComp.runWith_pure]

/-! ### Part 3: Pivot-solving `deliverD` -/

private def deliverDStepReal (c κ : ℕ) (sender : Fin 2) (otId slotC : ℕ) (d : SimSenderData)
    (dBit e0 e1 : Bool) (real : RealFlatState) : RealFlatState :=
  let surv0 := survSide κ d.cSBits d.cRBits 0
  let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
  let nextPh := match real.hyb.senderPhase sender otId with
    | .waitD rd => SenderOTPhase.waitFinal rd slotC e0 e1
    | ph => ph
  let b0 := real.hcom.hcom.bank sender
  let op' := Function.update (Function.update b0.opened
    (eOpenList c κ otId surv0 delta0 dBit d.slot0) (some e0))
    (eOpenList c κ otId surv0 delta0 (!dBit) d.slot1) (some e1)
  { real with
    hyb := real.hyb.setSender sender otId nextPh
    hcom := { real.hcom with
      hcom := { bank := Function.update real.hcom.hcom.bank sender { b0 with opened := op' } } } }

private def deliverDSimOf (c κ : ℕ) (sender : Fin 2) (otId slotC : ℕ) (d : SimSenderData)
    (s1 : ComOTSimState) (dBit e0 e1 : Bool) : ComOTSimState :=
  let surv0 := survSide κ d.cSBits d.cRBits 0
  let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
  let s2 := (s1.openSlot sender (eOpenList c κ otId surv0 delta0 dBit d.slot0) e0).openSlot
    sender (eOpenList c κ otId surv0 delta0 (!dBit) d.slot1) e1
  s2.setSender sender otId (.waitFinal d slotC e0 e1)

private theorem runWith_deliverD_corruptRecv {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    (hrC : (1 - sender) ∈ C) {otId slotC : ℕ} (hot : otId < otCap κ) (hSlotC : slotC < cap κ)
    {d : SimSenderData} (hph : sim.simSender sender otId = .waitD d)
    (hCD : (sim.simHCom.hcom.bank (1 - sender)).comDelivered slotC = true) :
    let r := 1 - sender
    let rBank := sim.simHCom.hcom.bank r
    let cBit := (rBank.bits slotC).getD false
    let m0 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot0).getD false
    let m1 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot1).getD false
    let z := if cBit then m1 else m0
    let ideal' := ideal.setOT sender otId
      { ideal.otSlots sender otId with
        recvSub := some ⟨slotC, d.slotOut⟩
        outputBit := some z
        recvDelivered := true }
    let rU := simBlockABranch (cap κ) κ sender otId 0 d sim
    let ec := z ^^ rU
    ProbOracleComp.runWith (idealPureOracle C) (do
      let _ ← queryNet (.inl (r, .comOTRecv otId slotC d.slotOut))
      let _ ← queryNet (.inr (.deliverRecvOT sender otId))
      let out ← queryNet (.inl (r, .queryOT sender otId))
      let z0 := match out with | .inl (some (.otRecvDone _ _ _ _ _ v)) => v | _ => false
      let ec0 := z0 ^^ rU
      let enc ← ProbOracleComp.sample unifBool
      pure (if cBit then (enc, ec0) else (ec0, enc))) ideal =
    unifBool.eval.map fun enc => ((if cBit then (enc, ec) else (ec, enc)), ideal') := by
  intro r rBank cBit m0 m1 z ideal' rU ec
  have hS0 := hInv.senderSlot sender hs otId hot
  have hSSub := hS0.dataSub d (by simp [hph, SimSenderPhase.data?])
  have hSVal := hS0.idealSubValid _ hSSub
  have hNoR := hS0.corruptRecvNoEarlySub hrC (by simp [hph, SimSenderPhase.stage])
  have hCapR := (hInv.bankRel r).idealCap
  have hBitsC : (ideal.hcomAnd.hcom.bank r).bits slotC = rBank.bits slotC :=
    ((hInv.bankRel r).corruptBits hrC slotC hSlotC).symm
  have hCSome : (rBank.bits slotC).isSome = true := (hInv.bankRel r).comDelBits slotC hCD
  obtain ⟨vC, hvC⟩ := Option.isSome_iff_exists.mp hCSome
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hSVal.2.2.2.1
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hSVal.2.2.2.2
  have hcBitEq : cBit = vC := by simp [cBit, hvC]
  have hzEq : z = if vC then v1 else v0 := by simp [z, hcBitEq, m0, m1, hv0, hv1]
  have hIdCBit : (ideal.hcomAnd.hcom.bank r).bits slotC = some vC := by rw [hBitsC, hvC]
  have hIdCBit' : (ideal.hcomAnd.hcom.bank (1 - sender)).bits slotC = some vC := hIdCBit
  let ideal1 := ideal.setOT sender otId
    { ideal.otSlots sender otId with recvSub := some ⟨slotC, d.slotOut⟩ }
  have hStep1 : routedPure C ComOTState.stepInput ComOTState.stepBackdoor
      (.inl (r, .comOTRecv otId slotC d.slotOut)) ideal = (.inl none, ideal1) := by
    rw [routedPure_inl]
    simp [r, hrC, ComOTState.stepInput, hInv.otCapEq, hot, hCapR, hSlotC, hSVal.2.2.1,
      hIdCBit, hNoR.1, ideal1]
  have hStep2 : routedPure C ComOTState.stepInput ComOTState.stepBackdoor
      (.inr (.deliverRecvOT sender otId)) ideal1 = (.inr .ack, ideal') := by
    rw [routedPure_inr]
    have hSetEq : ideal1.setOT sender otId
        { ideal1.otSlots sender otId with
          recvDelivered := true
          outputBit := some z } = ideal' := by
      simp [ideal1, ideal', ComOTState.setOT, Function.update_idem]
    rw [← hSetEq]
    simp [ComOTState.stepBackdoor, ideal1, ComOTState.setOT, hInv.otCapEq, hot,
      hNoR.2.1, hNoR.2.2, ComOTState.evalOT?, hSSub, hv0, hv1, hIdCBit', hzEq]
  have hStep3 : routedPure C ComOTState.stepInput ComOTState.stepBackdoor
      (.inl (r, .queryOT sender otId)) ideal' =
      (.inl (some (.otRecvDone sender otId d.slot0 d.slot1 d.slotOut z)), ideal') := by
    rw [routedPure_inl]
    simp [r, hrC, ComOTState.stepInput, ideal', ComOTState.setOT, hInv.otCapEq,
      show 1 - sender ≠ sender by omega, hSSub]
  rw [ProbOracleComp.runWith_bind]
  erw [ProbOracleComp.runWith_query]
  simp only [idealPureOracle, hStep1, PMF.pure_bind]
  rw [ProbOracleComp.runWith_bind]
  erw [ProbOracleComp.runWith_query]
  simp only [idealPureOracle, hStep2, PMF.pure_bind]
  rw [ProbOracleComp.runWith_bind]
  erw [ProbOracleComp.runWith_query]
  simp only [idealPureOracle, hStep3, PMF.pure_bind, ProbOracleComp.runWith_sample_bind,
    ProbOracleComp.runWith_pure, ← PMF.bind_pure_comp, Function.comp_def]
  rfl

private theorem deliverD_leaf {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} (hs : sender ∉ C) {otId slotC : ℕ} (hot : otId < otCap κ)
    {d : SimSenderData} (hph : s1.simSender sender otId = .waitD d)
    {dBit : Bool}
    (hdBit : (s1.simHCom.hcom.bank (1 - sender)).opened (dOpenList (cap κ) κ otId slotC) =
      some dBit)
    (e0 e1 : Bool) (τ₁ τ₂ : FullTape (otCap κ) κ)
    (hEffA : ∀ r' b',
      effA C (cap κ) κ sender otId (deliverDSimOf (cap κ) κ sender otId slotC d s1 dBit e0 e1) ideal
          (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.deliverD sender otId slotC))) s1
            (deliverDSimOf (cap κ) κ sender otId slotC d s1 dBit e0 e1) track sender otId)
          (getSlotTape τ₁ sender otId) r' b' =
        effA C (cap κ) κ sender otId s1 ideal (track sender otId) (getSlotTape τ₂ sender otId)
          r' b')
    (hTapeNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → getSlotTape τ₁ s' ot' = getSlotTape τ₂ s' ot')
    (hOther : (getSlotTape τ₁ sender otId).cS = (getSlotTape τ₂ sender otId).cS ∧
      (getSlotTape τ₁ sender otId).b = (getSlotTape τ₂ sender otId).b ∧
      (getSlotTape τ₁ sender otId).u = (getSlotTape τ₂ sender otId).u) :
    let sim' := deliverDSimOf (cap κ) κ sender otId slotC d s1 dBit e0 e1
    let track' := updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.deliverD sender otId slotC))) s1 sim' track
    deliverDStepReal (cap κ) κ sender otId slotC d dBit e0 e1
        (realOf C (cap κ) (otCap κ) κ s1 ideal track τ₂) =
      realOf C (cap κ) (otCap κ) κ sim' ideal track' τ₁ := by
  intro sim' track'
  let surv0 := survSide κ d.cSBits d.cRBits 0
  let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
  let ops : List (List ℕ × Bool) :=
    [(eOpenList (cap κ) κ otId surv0 delta0 dBit d.slot0, e0),
     (eOpenList (cap κ) κ otId surv0 delta0 (!dBit) d.slot1, e1)]
  have hTrEq : track' = track.set sender otId
      { track sender otId with sOpenedE := true, sDBit := dBit, sE0 := e0, sE1 := e1 } := by
    simp [track', updateTrack, hs, hot, hph, sim', deliverDSimOf, ComOTSimState.setSender, hdBit]
  have hNU : ∀ p ∈ ops, p.1.all (· < cap κ) = false := by
    intro p hp
    simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact eOpenList_not_user ..
  have hEffCS : ∀ pIdx,
      effCS κ (track' sender otId) (getSlotTape τ₁ sender otId) pIdx =
        effCS κ (track sender otId) (getSlotTape τ₂ sender otId) pIdx := fun pIdx => by
    rw [hTrEq]
    simp [MidTrack.set, effCS, hOther.1]
  have hStep := realOf_sender_openSlots_step (C := C) (cap := cap) (otCap := otCap) (κ := κ)
    (sim := s1) (ideal := ideal) (ideal' := ideal) (track := track) (track' := track')
    hs ops (.waitFinal d slotC e0 e1) hNU rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun s' ot' hne => by
      rw [hTrEq]
      exact MidTrack.set_ne track sender s' otId ot' _ hne)
    (by
      rw [hTrEq]
      simp [MidTrack.set, SlotTrack.RecvSame])
    τ₁ τ₂ hEffA hEffCS hTapeNe ⟨hOther.2.1, hOther.2.2⟩
  rw [show sim' = (ops.foldl (fun s p => s.openSlot sender p.1 p.2) s1).setSender sender otId
    (.waitFinal d slotC e0 e1) from rfl, hStep]
  dsimp only [deliverDStepReal, ops, List.foldl]
  congr 1
  congr 1
  have hPhSim : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ₂).hyb.senderPhase sender otId =
      .waitD (realSenderData C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ₂ sender otId) d (numRots κ) (numPairs κ)) := by
    simp [realOf, realSenderPhase, hs, hph]
  have hDataEq : realSenderData C (cap κ) κ sender otId sim' ideal (track' sender otId)
      (getSlotTape τ₁ sender otId) d (numRots κ) (numPairs κ) =
      realSenderData C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ₂ sender otId) d (numRots κ) (numPairs κ) :=
    realSenderData_congr_eff rfl rfl rfl rfl rfl rfl rfl (fun r b _ => hEffA r b)
      (fun p _ => hEffCS p)
  rw [hPhSim]
  simp only [realSenderPhase, hs, ↓reduceIte, ComOTSimState.setSender, Function.update_self]
  exact congrArg (fun rd => SenderOTPhase.waitFinal rd slotC e0 e1) hDataEq.symm

private theorem deliverD_track_and_bitsR {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {track : MidTrack} {sender : Fin 2} (hs : sender ∉ C)
    {otId slotC : ℕ} (hot : otId < otCap κ) {d : SimSenderData}
    (hph : s1.simSender sender otId = .waitD d) {dBit : Bool}
    (hdBit : (s1.simHCom.hcom.bank (1 - sender)).opened (dOpenList (cap κ) κ otId slotC) =
      some dBit) (e0 e1 : Bool) :
    let sim' := deliverDSimOf (cap κ) κ sender otId slotC d s1 dBit e0 e1
    updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.deliverD sender otId slotC))) s1 sim' track =
      track.set sender otId
        { track sender otId with sOpenedE := true, sDBit := dBit, sE0 := e0, sE1 := e1 } ∧
    (sim'.simHCom.hcom.bank (1 - sender)).bits = (s1.simHCom.hcom.bank (1 - sender)).bits :=
  ⟨by simp [updateTrack, hs, hot, hph, deliverDSimOf, ComOTSimState.setSender, hdBit],
    by simp [deliverDSimOf, ComOTSimState.setSender, ComOTSimState.openSlot,
      ComOTSimState.setBank, Function.update_of_ne (show 1 - sender ≠ sender by omega)]⟩

private theorem midKernel_deliverD_waitD_corrupt {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv1 : GoodInv C cap otCap κ s1 ideal track) {sender : Fin 2} (hs : sender ∉ C)
    (hrC : (1 - sender) ∈ C) {otId slotC : ℕ} (hot : otId < otCap κ) (hSlotC : slotC < cap κ)
    {d : SimSenderData} (hph : s1.simSender sender otId = .waitD d)
    (hCD : (s1.simHCom.hcom.bank (1 - sender)).comDelivered slotC = true)
    {dBit : Bool}
    (hdBit : (s1.simHCom.hcom.bank (1 - sender)).opened (dOpenList (cap κ) κ otId slotC) =
      some dBit)
    {k0 : ℕ} (hk0 : k0 < privRep κ)
    (hPiv0 : pivOf C sender (track sender otId) 0 = some k0)
    (hNone0 : ∀ br, (if (1 - sender) ∈ C then
      br == !((s1.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
      else true) = true →
      s1.simABits sender otId (rotIdx κ 0 k0 (trSurv κ (track sender otId) 0 k0))
        ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ br) = none)
    (hPiv0Form : ∀ (br : Bool)
      (_hbr : (if (1 - sender) ∈ C then
        br == !((s1.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
        else true) = true)
      (τ : FullTape (otCap κ) κ),
      let rd := realSenderData C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
      let m0 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot0).getD false
      let m1 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot1).getD false
      (senderBlockA κ rd br 0 ^^ (if br == dBit then m0 else m1)) =
        ((lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩
            ⟨rotIdx κ 0 k0 (trSurv κ (track sender otId) 0 k0),
              rotIdx_lt (by unfold majWidth; omega) hk0 _⟩
            ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ br)).get τ ^^
          (blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0 br ^^
            (if br == dBit then m0 else m1))))
    (hM0Indep : ∀ (br β' v : Bool) (τ : FullTape (otCap κ) κ),
      let m0 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot0).getD false
      let m1 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot1).getD false
      let M0 : Bool → FullTape (otCap κ) κ → Bool := fun br τ =>
        blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0 br ^^
          (if br == dBit then m0 else m1)
      M0 br ((lensA sender ⟨otId, hot⟩
          ⟨rotIdx κ 0 k0 (trSurv κ (track sender otId) 0 k0),
            rotIdx_lt (by unfold majWidth; omega) hk0 _⟩ β').set τ v) = M0 br τ) :
    let r := 1 - sender
    let rBank := s1.simHCom.hcom.bank r
    let rdOf : FullTape (otCap κ) κ → SenderOTData := fun τ =>
      realSenderData C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
    let m0 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot0).getD false
    let m1 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot1).getD false
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let (e0, e1) ← (do
        let _ ← queryNet (.inl (r, .comOTRecv otId slotC d.slotOut))
        let _ ← queryNet (.inr (.deliverRecvOT sender otId))
        let out ← queryNet (.inl (r, .queryOT sender otId))
        let z := match out with | .inl (some (.otRecvDone _ _ _ _ _ v)) => v | _ => false
        let cBit := (rBank.bits slotC).getD false
        let rU := simBlockABranch (cap κ) κ sender otId 0 d s1
        let ec := z ^^ rU
        let enc ← ProbOracleComp.sample unifBool
        pure (if cBit then (enc, ec) else (ec, enc)))
      return (.ack, deliverDSimOf (cap κ) κ sender otId slotC d s1 dBit e0 e1)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (deliverDStepReal (cap κ) κ sender otId slotC d dBit
          (senderBlockA κ (rdOf τ) dBit 0 ^^ m0)
          (senderBlockA κ (rdOf τ) (!dBit) 0 ^^ m1)
          (realOf C (cap κ) (otCap κ) κ s1 ideal track τ)))) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.deliverD sender otId slotC))) s1 s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro r rBank rdOf m0 m1 simComp
  have hS0 := hInv1.senderSlot sender hs otId hot
  have hCAll : (track sender otId).sOpenedCoin = numPairs κ := by
    simpa [hph] using hS0.sOpenedCoinEq
  have hEF : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hd : (s1.simSender sender otId).data? = some d := by simp [hph, SimSenderPhase.data?]
  have hStage : 8 ≤ (s1.simSender sender otId).stage := by simp [hph, SimSenderPhase.stage]
  have hSSub := hS0.dataSub d hd
  let pRot0 := rotIdx κ 0 k0 (trSurv κ (track sender otId) 0 k0)
  have hpRot0Lt : pRot0 < numRots κ := rotIdx_lt (by unfold majWidth; omega) hk0 _
  let M0 : Bool → FullTape (otCap κ) κ → Bool := fun br τ =>
    blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0 br ^^
      (if br == dBit then m0 else m1)
  let cBit := (rBank.bits slotC).getD false
  let uCom := (rBank.bits (uSlot (cap κ) κ otId)).getD false
  have hXorD :=
    ((hInv1.bankRel r).corruptOpenedXor hrC (dOpenList (cap κ) κ otId slotC) dBit hdBit).2
  simp only [dOpenList, xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hXorD
  have hdBitEq : dBit = (uCom ^^ cBit) := hXorD
  let z := if cBit then m1 else m0
  let ideal' := ideal.setOT sender otId
    { ideal.otSlots sender otId with
      recvSub := some ⟨slotC, d.slotOut⟩, outputBit := some z, recvDelivered := true }
  let rU := simBlockABranch (cap κ) κ sender otId 0 d s1
  let ec := z ^^ rU
  let L := lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨pRot0, hpRot0Lt⟩
    ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ !uCom)
  have hRunCor := runWith_deliverD_corruptRecv hInv1 hs hrC hot hSlotC hph hCD
  dsimp only [simComp]
  rw [ProbOracleComp.runWith_bind]
  erw [hRunCor]
  simp only [pmf_norm, ProbOracleComp.runWith_pure]
  erw [PMF.bind_pure_comp]
  have hEcEq : ∀ τ,
      (senderBlockA κ (rdOf τ) uCom 0 ^^ (if uCom == dBit then m0 else m1)) = ec := fun τ => by
    rw [corruptRecv_senderBlockA_eq_simBlockABranch hInv1 hs hrC hot
      (j := 0) (by unfold majWidth; omega) hd hStage hCAll τ]
    have hM : (if uCom == dBit then m0 else m1) = z := by
      dsimp only [z]
      rw [hdBitEq]
      cases uCom <;> cases cBit <;> rfl
    rw [hM]
    exact Bool.xor_comm ..
  have hEncEq : ∀ τ,
      (senderBlockA κ (rdOf τ) (!uCom) 0 ^^ (if (!uCom) == dBit then m0 else m1)) =
      (L.get τ ^^ M0 (!uCom) τ) := fun τ => hPiv0Form (!uCom) (by simp [hrC, r, rBank, uCom]) τ
  have hPair : ∀ τ,
      (senderBlockA κ (rdOf τ) dBit 0 ^^ m0, senderBlockA κ (rdOf τ) (!dBit) 0 ^^ m1) =
      (if cBit then (L.get τ ^^ M0 (!uCom) τ) else ec,
       if cBit then ec else (L.get τ ^^ M0 (!uCom) τ)) := fun τ => by
    have h1 := hEcEq τ
    have h2 := hEncEq τ
    cases hc : cBit <;> cases hu : uCom <;> simp [hdBitEq, hc, hu] at h1 h2 ⊢ <;> simp [h1, h2]
  have hRewriteLHS : (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map (fun τ =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (deliverDStepReal (cap κ) κ sender otId slotC d dBit
            (senderBlockA κ (rdOf τ) dBit 0 ^^ m0) (senderBlockA κ (rdOf τ) (!dBit) 0 ^^ m1)
            (realOf C (cap κ) (otCap κ) κ s1 ideal track τ)))) =
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (deliverDStepReal (cap κ) κ sender otId slotC d dBit
            (if cBit then (L.get τ ^^ M0 (!uCom) τ) else ec)
            (if cBit then ec else (L.get τ ^^ M0 (!uCom) τ))
            (realOf C (cap κ) (otCap κ) κ s1 ideal track τ))) :=
    congrArg (PMF.map · _) (funext fun τ => congrArg (fun p : Bool × Bool =>
      ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (deliverDStepReal (cap κ) κ sender otId slotC d dBit p.1 p.2
          (realOf C (cap κ) (otCap κ) κ s1 ideal track τ)))) (hPair τ))
  rw [hRewriteLHS, L.uniform_bind_xor_set (M0 (!uCom)) (fun τ v => hM0Indep (!uCom) _ v τ)
    (fun enc τ => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (deliverDStepReal (cap κ) κ sender otId slotC d dBit
        (if cBit then enc else ec) (if cBit then ec else enc)
        (realOf C (cap κ) (otCap κ) κ s1 ideal track τ))))]
  refine congrArg (unifBool.eval.bind ·) (funext fun enc =>
    congrArg (PMF.map · _) (funext fun τ =>
      congrArg (fun s => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C s)) ?_))
  let e0 := if cBit then enc else ec
  let e1 := if cBit then ec else enc
  let sim' := deliverDSimOf (cap κ) κ sender otId slotC d s1 dBit e0 e1
  let track' := updateTrack C (cap κ) (otCap κ) κ
    (.inr (.outer (.deliverD sender otId slotC))) s1 sim' track
  let τ₂ := L.set τ (enc ^^ M0 (!uCom) τ)
  rw [show (if cBit then (enc, ec) else (ec, enc)).1 = e0 by dsimp only [e0]; cases cBit <;> rfl,
    show (if cBit then (enc, ec) else (ec, enc)).2 = e1 by dsimp only [e1]; cases cBit <;> rfl,
    realOf_ideal_corruptRecvOT_eq (ideal := ideal) (ideal' := ideal') hrC rfl (fun s' ot' => by
      by_cases h : s' = sender ∧ ot' = otId
      · rcases h with ⟨rfl, rfl⟩
        simp [ideal', ComOTState.setOT]
      · rw [setOT_ne ideal sender s' otId ot' _ (not_and_or.mp h)])
      (fun s' ot' hne => setOT_ne ideal sender s' otId ot' _ hne) τ]
  have hTP := lensA_tape_props (sender := sender) (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot0, hpRot0Lt⟩)
    (β := (track sender otId).sDelta (pairIdx κ 0 k0) ^^ !uCom) (v := enc ^^ M0 (!uCom) τ) τ
  refine deliverD_leaf hs hot hph hdBit e0 e1 τ τ₂ (fun r' b' => ?_) hTP.1 hTP.2
  obtain ⟨hTrEq, hBitsR⟩ := deliverD_track_and_bitsR (C := C) (cap := cap) (otCap := otCap)
    (track := track) hs hot hph hdBit e0 e1
  have hTargEq : targetE sender otId ideal
      { track sender otId with sOpenedE := true, sDBit := dBit, sE0 := e0, sE1 := e1 } (!uCom) =
      (enc ^^ (if (!uCom) == dBit then m0 else m1)) := by
    unfold targetE
    simp only [hSSub]
    cases hc : cBit <;> cases hu : uCom <;> simp [e0, e1, hdBitEq, hc, hu, m0, m1]
  have hRaw2 : rawA s1 κ sender otId (getSlotTape τ₂ sender otId) pRot0
      ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ !uCom) = (enc ^^ M0 (!uCom) τ) := by
    dsimp only [τ₂, L]
    exact rawA_lensA_self (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot0, hpRot0Lt⟩)
      (hNone0 (!uCom) (by dsimp only [r, rBank, uCom]; simp [hrC])) _ _
  have hRawNe : ∀ r0 b0,
      ¬(r0 = pRot0 ∧ b0 = ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ !uCom)) →
      rawA sim' κ sender otId (getSlotTape τ sender otId) r0 b0 =
        rawA s1 κ sender otId (getSlotTape τ₂ sender otId) r0 b0 := fun r0 b0 hne => by
    change rawA s1 κ sender otId (getSlotTape τ sender otId) r0 b0 =
      rawA s1 κ sender otId (getSlotTape τ₂ sender otId) r0 b0
    exact (rawA_lensA_ne (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot0, hpRot0Lt⟩)
      (not_and_or.mp hne) _ τ).symm
  by_cases hHit : r' = pRot0 ∧ b' = ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ !uCom)
  · rcases hHit with ⟨rfl, rfl⟩
    unfold effA
    rw [decodeRot_rotIdx hk0]
    dsimp only
    have hBr : ((track sender otId).sDelta (pairIdx κ 0 k0) ^^
        ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ !uCom)) = !uCom := by
      cases (track sender otId).sDelta (pairIdx κ 0 k0) <;> cases uCom <;> rfl
    have hPiv0' : (track sender otId).pivot 0 = some k0 := by simpa [pivOf, hrC] using hPiv0
    rw [hTrEq]
    simp only [MidTrack.set, Function.update_self, hBitsR, hBr, hrC,
      show ((s1.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false = uCom
        from rfl,
      trSurv, beq_self_eq_true, hPiv0', pivOf, Bool.and_self, ↓reduceIte, hEF,
      Bool.false_eq_true, hTargEq, hRaw2]
    change ((enc ^^ (if ((!uCom) == dBit) = true then m0 else m1)) ^^
        blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0 (!uCom)) =
      (enc ^^ (blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0
        (!uCom) ^^ (if ((!uCom) == dBit) = true then m0 else m1)))
    cases enc <;> cases (if ((!uCom) == dBit) = true then m0 else m1) <;>
      cases blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0
        (!uCom) <;> rfl
  · rw [hTrEq]
    simp only [MidTrack.set, Function.update_self]
    refine effA_eq_of_same_piv ⟨rfl, rfl, rfl, rfl⟩ (by rw [hBitsR]) (hRawNe r' b' hHit)
      fun {j' k' side'} hD hS hP hBr => ?_
    have hBr' := hBr hrC
    by_cases hB0 : j' = 0
    · exfalso
      rw [hB0, hPiv0, Option.some.injEq] at hP
      have hR0 : r' = pRot0 := by
        rw [← rotIdx_decodeRot κ r', hD]
        dsimp only [pRot0]
        rw [hS, hB0, ← hP]
      rw [hB0, ← hP] at hBr'
      change ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ b') = !uCom at hBr'
      exact hHit ⟨hR0, by
        revert hBr'
        cases (track sender otId).sDelta (pairIdx κ 0 k0) <;> cases b' <;> cases uCom <;> decide⟩
    · simp only [hB0, ↓reduceIte]
      by_cases hLt : j' < (track sender otId).sOpenedAlign
      · simp only [hLt, ↓reduceIte, hBr']
        have hB0Inv : block0Val C κ sender otId sim' ideal
            { track sender otId with sOpenedE := true, sDBit := dBit, sE0 := e0, sE1 := e1 }
            (getSlotTape τ sender otId) (!uCom) =
            block0Val C κ sender otId s1 ideal (track sender otId)
              (getSlotTape τ₂ sender otId) (!uCom) := by
          unfold block0Val
          simp only [↓reduceIte, hEF, Bool.false_eq_true, hTargEq, hPiv0]
          have hOth2 : blockOthers C κ sender otId s1 (track sender otId)
              (getSlotTape τ₂ sender otId) 0 (!uCom) =
              blockOthers C κ sender otId s1 (track sender otId)
                (getSlotTape τ sender otId) 0 (!uCom) :=
            blockOthers_congr_rawA rfl (fun _ _ => rfl) (fun _ _ => rfl) fun k hk hne =>
              rawA_lensA_ne (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot0, hpRot0Lt⟩)
                (Or.inl (rotIdx_ne_of_idx_ne hk hk0 fun h =>
                  hne (hPiv0.trans (congrArg some h.symm)))) _ τ
          rw [show rotIdx κ 0 k0 (trSurv κ (track sender otId) 0 k0) = pRot0 from rfl, hRaw2, hOth2]
          dsimp only [M0]
          cases enc <;> cases (if ((!uCom) == dBit) = true then m0 else m1) <;>
            cases blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0
              (!uCom) <;> rfl
        have hOthEq : blockOthers C κ sender otId sim'
            { track sender otId with sOpenedE := true, sDBit := dBit, sE0 := e0, sE1 := e1 }
            (getSlotTape τ sender otId) j' (!uCom) =
            blockOthers C κ sender otId s1 (track sender otId)
              (getSlotTape τ₂ sender otId) j' (!uCom) :=
          blockOthers_congr_rawA rfl (fun _ _ => rfl) (fun _ _ => rfl) fun k hk _ =>
            hRawNe _ _ fun ⟨hEq, _⟩ => rotIdx_ne_of_block_ne hk hk0 hB0 hEq
        rw [hB0Inv, hOthEq]
      · simp only [hLt, ↓reduceIte]
        exact hRawNe r' b' hHit

private theorem midKernel_deliverD_waitD_honest {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv1 : GoodInv C cap otCap κ s1 ideal track) {sender : Fin 2} (hs : sender ∉ C)
    (hrC : (1 - sender) ∉ C) {otId slotC : ℕ} (hot : otId < otCap κ)
    {d : SimSenderData} (hph : s1.simSender sender otId = .waitD d)
    {dBit : Bool}
    (hdBit : (s1.simHCom.hcom.bank (1 - sender)).opened (dOpenList (cap κ) κ otId slotC) =
      some dBit)
    {k0 : ℕ} (hk0 : k0 < privRep κ)
    (hPiv0 : pivOf C sender (track sender otId) 0 = some k0)
    (hNone0 : ∀ br, (if (1 - sender) ∈ C then
      br == !((s1.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
      else true) = true →
      s1.simABits sender otId (rotIdx κ 0 k0 (trSurv κ (track sender otId) 0 k0))
        ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ br) = none)
    (hPiv0Form : ∀ (br : Bool)
      (_hbr : (if (1 - sender) ∈ C then
        br == !((s1.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
        else true) = true)
      (τ : FullTape (otCap κ) κ),
      let rd := realSenderData C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
      let m0 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot0).getD false
      let m1 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot1).getD false
      (senderBlockA κ rd br 0 ^^ (if br == dBit then m0 else m1)) =
        ((lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩
            ⟨rotIdx κ 0 k0 (trSurv κ (track sender otId) 0 k0),
              rotIdx_lt (by unfold majWidth; omega) hk0 _⟩
            ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ br)).get τ ^^
          (blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0 br ^^
            (if br == dBit then m0 else m1))))
    (hM0Indep : ∀ (br β' v : Bool) (τ : FullTape (otCap κ) κ),
      let m0 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot0).getD false
      let m1 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot1).getD false
      let M0 : Bool → FullTape (otCap κ) κ → Bool := fun br τ =>
        blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0 br ^^
          (if br == dBit then m0 else m1)
      M0 br ((lensA sender ⟨otId, hot⟩
          ⟨rotIdx κ 0 k0 (trSurv κ (track sender otId) 0 k0),
            rotIdx_lt (by unfold majWidth; omega) hk0 _⟩ β').set τ v) = M0 br τ) :
    let rdOf : FullTape (otCap κ) κ → SenderOTData := fun τ =>
      realSenderData C (cap κ) κ sender otId s1 ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
    let m0 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot0).getD false
    let m1 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot1).getD false
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let (e0, e1) ← (do
        let x0 ← ProbOracleComp.sample unifBool
        let x1 ← ProbOracleComp.sample unifBool
        pure (x0, x1))
      return (.ack, deliverDSimOf (cap κ) κ sender otId slotC d s1 dBit e0 e1)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (deliverDStepReal (cap κ) κ sender otId slotC d dBit
          (senderBlockA κ (rdOf τ) dBit 0 ^^ m0)
          (senderBlockA κ (rdOf τ) (!dBit) 0 ^^ m1)
          (realOf C (cap κ) (otCap κ) κ s1 ideal track τ)))) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.deliverD sender otId slotC))) s1 s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro rdOf m0 m1 simComp
  have hS0 := hInv1.senderSlot sender hs otId hot
  have hEF : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hSSub := hS0.dataSub d (by simp [hph, SimSenderPhase.data?])
  have hk00 : k0 = 0 := by simpa [pivOf, hrC] using hPiv0.symm
  let pRot0 := rotIdx κ 0 k0 (trSurv κ (track sender otId) 0 k0)
  have hpRot0Lt : pRot0 < numRots κ := rotIdx_lt (by unfold majWidth; omega) hk0 _
  let M0 : Bool → FullTape (otCap κ) κ → Bool := fun br τ =>
    blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0 br ^^
      (if br == dBit then m0 else m1)
  let β0 := (track sender otId).sDelta (pairIdx κ 0 k0) ^^ dBit
  let β1 := (track sender otId).sDelta (pairIdx κ 0 k0) ^^ !dBit
  have hβNe : β0 ≠ β1 := by
    dsimp only [β0, β1]
    cases (track sender otId).sDelta (pairIdx κ 0 k0) <;> cases dBit <;> decide
  let L0 := lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨pRot0, hpRot0Lt⟩ β0
  let L1 := lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨pRot0, hpRot0Lt⟩ β1
  have hE0Eq : ∀ τ, (senderBlockA κ (rdOf τ) dBit 0 ^^ m0) = (L0.get τ ^^ M0 dBit τ) := fun τ => by
    dsimp only [rdOf, m0, L0, M0]
    simpa using hPiv0Form dBit (by simp [hrC]) τ
  have hE1Eq : ∀ τ, (senderBlockA κ (rdOf τ) (!dBit) 0 ^^ m1) = (L1.get τ ^^ M0 (!dBit) τ) :=
    fun τ => by
      have hne : ((!dBit) == dBit) = false := by cases dBit <;> rfl
      dsimp only [rdOf, m1, L1, M0]
      simpa only [hne, Bool.false_eq_true, ↓reduceIte] using hPiv0Form (!dBit) (by simp [hrC]) τ
  dsimp only [simComp]
  rw [ProbOracleComp.runWith_bind]
  simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
    PMF.bind_bind, PMF.pure_bind]
  erw [PMF.bind_pure_comp]
  simp_rw [hE0Eq, hE1Eq]
  rw [uniform_bind_xor_set₂ L0 L1 (M0 dBit) (M0 (!dBit))
    (fun τ v => by simp [L0, L1, lensA, updateSlotTape_self, Function.update_of_ne hβNe.symm])
    (fun τ v => hM0Indep dBit _ v τ) (fun τ v => hM0Indep (!dBit) _ v τ)
    (fun τ v => hM0Indep (!dBit) _ v τ)
    (fun e0 e1 τ => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (deliverDStepReal (cap κ) κ sender otId slotC d dBit e0 e1
        (realOf C (cap κ) (otCap κ) κ s1 ideal track τ))))]
  refine congrArg (unifBool.eval.bind ·) (funext fun e0 =>
    congrArg (unifBool.eval.bind ·) (funext fun e1 =>
      congrArg (PMF.map · _) (funext fun τ =>
        congrArg (fun s => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C s)) ?_)))
  let τ₂ := L0.set (L1.set τ (e1 ^^ M0 (!dBit) τ))
    (e0 ^^ M0 dBit (L1.set τ (e1 ^^ M0 (!dBit) τ)))
  have hM0Same : M0 dBit (L1.set τ (e1 ^^ M0 (!dBit) τ)) = M0 dBit τ := hM0Indep dBit _ _ τ
  let sim' := deliverDSimOf (cap κ) κ sender otId slotC d s1 dBit e0 e1
  let track' := updateTrack C (cap κ) (otCap κ) κ
    (.inr (.outer (.deliverD sender otId slotC))) s1 sim' track
  have hTP := lensA2_tape_props (sender := sender) (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot0, hpRot0Lt⟩)
    (β₀ := β0) (β₁ := β1) (v₀ := e0 ^^ M0 dBit (L1.set τ (e1 ^^ M0 (!dBit) τ)))
    (v₁ := e1 ^^ M0 (!dBit) τ) τ
  refine deliverD_leaf hs hot hph hdBit e0 e1 τ τ₂ (fun r' b' => ?_) hTP.1 hTP.2
  obtain ⟨hTrEq, hBitsR⟩ := deliverD_track_and_bitsR (C := C) (cap := cap) (otCap := otCap)
    (track := track) hs hot hph hdBit e0 e1
  have hRawOther : ∀ r0 b0, r0 ≠ pRot0 →
      rawA sim' κ sender otId (getSlotTape τ sender otId) r0 b0 =
        rawA s1 κ sender otId (getSlotTape τ₂ sender otId) r0 b0 := fun r0 b0 hne =>
    (rawA_lensA2_ne (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot0, hpRot0Lt⟩) hne _ _ τ).symm
  have hRaw0 : rawA s1 κ sender otId (getSlotTape τ₂ sender otId) pRot0 β0 = (e0 ^^ M0 dBit τ) := by
    dsimp only [τ₂, L0, L1]
    rw [hM0Same]
    exact rawA_lensA_self (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot0, hpRot0Lt⟩)
      (hNone0 dBit (by simp [hrC])) _ _
  have hRaw1 : rawA s1 κ sender otId (getSlotTape τ₂ sender otId) pRot0 β1 =
      (e1 ^^ M0 (!dBit) τ) := by
    dsimp only [τ₂, L0, L1]
    exact rawA_lensA2_snd (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot0, hpRot0Lt⟩)
      hβNe (hNone0 (!dBit) (by simp [hrC])) _ _ _
  have hneD : ((!dBit) == dBit) = false := by cases dBit <;> rfl
  by_cases hHit : r' = pRot0
  · subst hHit
    unfold effA
    rw [decodeRot_rotIdx hk0]
    dsimp only
    rw [hTrEq]
    simp only [MidTrack.set, Function.update_self, hrC, ↓reduceIte, hk00, pivOf, trSurv,
      beq_self_eq_true, Bool.and_self, hEF, Bool.false_eq_true]
    by_cases hb0 : b' = β0
    · subst hb0
      have hBr : ((track sender otId).sDelta (pairIdx κ 0 0) ^^ β0) = dBit := by
        dsimp only [β0]
        rw [hk00]
        cases (track sender otId).sDelta (pairIdx κ 0 0) <;> cases dBit <;> rfl
      rw [hBr, hRaw0]
      unfold targetE
      simp only [hSSub, beq_self_eq_true, ↓reduceIte, M0]
      change ((e0 ^^ m0) ^^
          blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0 dBit) =
        (e0 ^^ (blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0
          dBit ^^ m0))
      cases e0 <;> cases m0 <;> cases blockOthers C κ sender otId s1 (track sender otId)
        (getSlotTape τ sender otId) 0 dBit <;> rfl
    · have hb1 : b' = β1 := by
        dsimp only [β0, β1] at hb0 ⊢
        revert hb0
        cases (track sender otId).sDelta (pairIdx κ 0 k0) <;> cases dBit <;> cases b' <;> decide
      subst hb1
      have hBr : ((track sender otId).sDelta (pairIdx κ 0 0) ^^ β1) = !dBit := by
        dsimp only [β1]
        rw [hk00]
        cases (track sender otId).sDelta (pairIdx κ 0 0) <;> cases dBit <;> rfl
      rw [hBr, hRaw1]
      unfold targetE
      simp only [hSSub, hneD, Bool.false_eq_true, ↓reduceIte, M0]
      change ((e1 ^^ m1) ^^
          blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0
            (!dBit)) =
        (e1 ^^ (blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0
          (!dBit) ^^ m1))
      cases e1 <;> cases m1 <;> cases blockOthers C κ sender otId s1 (track sender otId)
        (getSlotTape τ sender otId) 0 (!dBit) <;> rfl
  · rw [hTrEq]
    simp only [MidTrack.set, Function.update_self]
    refine effA_eq_of_same_piv ⟨rfl, rfl, rfl, rfl⟩ (by rw [hBitsR]) (hRawOther r' b' hHit)
      fun {j' k' side'} hD hS hP _ => ?_
    by_cases hB0 : j' = 0
    · exfalso
      simp only [pivOf, hrC, ↓reduceIte, Option.some.injEq] at hP
      have hR0 : r' = pRot0 := by
        rw [← rotIdx_decodeRot κ r', hD]
        dsimp only [pRot0]
        rw [hS, hB0, ← hP, hk00]
      exact hHit hR0
    · simp only [hB0, ↓reduceIte]
      by_cases hLt : j' < (track sender otId).sOpenedAlign
      · simp only [hLt, ↓reduceIte]
        have hB0Inv : ∀ br,
            block0Val C κ sender otId sim' ideal
              { track sender otId with sOpenedE := true, sDBit := dBit, sE0 := e0, sE1 := e1 }
              (getSlotTape τ sender otId) br =
            block0Val C κ sender otId s1 ideal (track sender otId)
              (getSlotTape τ₂ sender otId) br := fun br => by
          have hOth0 : blockOthers C κ sender otId s1 (track sender otId)
              (getSlotTape τ₂ sender otId) 0 br =
              blockOthers C κ sender otId s1 (track sender otId)
                (getSlotTape τ sender otId) 0 br :=
            blockOthers_congr_rawA rfl (fun _ _ => rfl) (fun _ _ => rfl) fun k hk hne =>
              (hRawOther _ _ (rotIdx_ne_of_idx_ne hk hk0 fun h =>
                hne (hPiv0.trans (congrArg some h.symm)))).symm
          unfold block0Val targetE
          simp only [↓reduceIte, hEF, Bool.false_eq_true, hSSub, hPiv0, hOth0]
          by_cases hbr : br = dBit
          · subst br
            change (if (dBit == dBit) = true then e0 ^^ m0 else e1 ^^ m1) =
              (rawA s1 κ sender otId (getSlotTape τ₂ sender otId) pRot0 β0 ^^ _)
            rw [hRaw0]
            simp only [beq_self_eq_true, ↓reduceIte, M0]
            cases e0 <;> cases m0 <;> cases blockOthers C κ sender otId s1 (track sender otId)
              (getSlotTape τ sender otId) 0 dBit <;> rfl
          · have hbr1 : br = !dBit := by
              cases br <;> cases dBit <;> first | rfl | exact absurd rfl hbr
            subst hbr1
            change (if ((!dBit) == dBit) = true then e0 ^^ m0 else e1 ^^ m1) =
              (rawA s1 κ sender otId (getSlotTape τ₂ sender otId) pRot0 β1 ^^ _)
            rw [hRaw1]
            simp only [hneD, Bool.false_eq_true, ↓reduceIte, M0]
            cases e1 <;> cases m1 <;> cases blockOthers C κ sender otId s1 (track sender otId)
              (getSlotTape τ sender otId) 0 (!dBit) <;> rfl
        have hOthEq : ∀ br, blockOthers C κ sender otId sim'
            { track sender otId with sOpenedE := true, sDBit := dBit, sE0 := e0, sE1 := e1 }
            (getSlotTape τ sender otId) j' br =
            blockOthers C κ sender otId s1 (track sender otId)
              (getSlotTape τ₂ sender otId) j' br := fun br =>
          blockOthers_congr_rawA rfl (fun _ _ => rfl) (fun _ _ => rfl) fun k hk _ =>
            hRawOther _ _ (rotIdx_ne_of_block_ne hk hk0 hB0)
        rw [hB0Inv, hOthEq]
      · simp only [hLt, ↓reduceIte]
        exact hRawOther r' b' hHit

/-- Main pivot-solving branch of `deliverD` when `s1.simSender sender otId = .waitD d` and
`rBank.opened ld = some dBit`. -/
private theorem midKernel_deliverD_waitD_open {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv1 : GoodInv C cap otCap κ s1 ideal track)
    {sender : Fin 2} (hs : sender ∉ C) {otId slotC : ℕ} (hot : otId < otCap κ)
    (hSlotC : slotC < cap κ) {d : SimSenderData} (hph : s1.simSender sender otId = .waitD d)
    (hAuthEq : (if (1 - sender) ∈ C then true else s1.simRecvAnn sender otId == some ⟨slotC,
      d.slotOut⟩) =
      (if (1 - sender) ∈ C then true else
        (if (1 - sender) ∈ C then none else (ideal.otSlots sender otId).recvSub) == some ⟨slotC,
          d.slotOut⟩))
    (hCond : (decide (slotC < cap κ) &&
      (if (1 - sender) ∈ C then true else s1.simRecvAnn sender otId == some ⟨slotC,
        d.slotOut⟩)) = true)
    (hDel : (s1.simHCom.hcom.bank (1 - sender)).comDelivered slotC = true ∧
      (s1.simHCom.hcom.bank (1 - sender)).openDelivered (dOpenList (cap κ) κ otId slotC) = true)
    {dBit : Bool}
    (hdBit : (s1.simHCom.hcom.bank (1 - sender)).opened (dOpenList (cap κ) κ otId slotC) =
      some dBit) :
    let r := 1 - sender
    let rBank := s1.simHCom.hcom.bank r
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let (e0, e1) ← if r ∈ C then
          (do
            let _ ← queryNet (.inl (r, .comOTRecv otId slotC d.slotOut))
            let _ ← queryNet (.inr (.deliverRecvOT sender otId))
            let out ← queryNet (.inl (r, .queryOT sender otId))
            let z := match out with | .inl (some (.otRecvDone _ _ _ _ _ v)) => v | _ => false
            let cBit := (rBank.bits slotC).getD false
            let rU := simBlockABranch (cap κ) κ sender otId 0 d s1
            let ec := z ^^ rU
            let enc ← ProbOracleComp.sample unifBool
            pure (if cBit then (enc, ec) else (ec, enc)))
        else
          (do
            let x0 ← ProbOracleComp.sample unifBool
            let x1 ← ProbOracleComp.sample unifBool
            pure (x0, x1))
      let surv0 := survSide κ d.cSBits d.cRBits 0
      let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
      let s2 :=
          (s1.openSlot sender (eOpenList (cap κ) κ otId surv0 delta0 dBit d.slot0) e0).openSlot
        sender (eOpenList (cap κ) κ otId surv0 delta0 (!dBit) d.slot1) e1
      return (.ack, s2.setSender sender otId (.waitFinal d slotC e0 e1))
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ s1 ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleDeliverD C (cap κ) κ sender otId slotC real.hyb)
          (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.deliverD sender otId slotC))) s1 s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro r rBank simComp
  have hS0 := hInv1.senderSlot sender hs otId hot
  have hCAll : (track sender otId).sOpenedCoin = numPairs κ := by
    simpa [hph] using hS0.sOpenedCoinEq
  have hEF : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hd : (s1.simSender sender otId).data? = some d := by simp [hph, SimSenderPhase.data?]
  have hStage : 8 ≤ (s1.simSender sender otId).stage ∧ s1.simSender sender otId ≠ .aborted := by
    simp [hph, SimSenderPhase.stage]
  have hSVal := hS0.idealSubValid _ (hS0.dataSub d hd)
  obtain ⟨k0, hk0, hPiv0, hNone0⟩ :=
    pivOf_some_and_none hInv1 hs hot (j := 0) (by unfold majWidth; omega) hStage hCAll hd
  let pRot0 := rotIdx κ 0 k0 (trSurv κ (track sender otId) 0 k0)
  have hpRot0Lt : pRot0 < numRots κ := rotIdx_lt (by unfold majWidth; omega) hk0 _
  let surv0 := survSide κ d.cSBits d.cRBits 0
  let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
  let rdOf : FullTape (otCap κ) κ → SenderOTData := fun τ =>
    realSenderData C (cap κ) κ sender otId s1 ideal (track sender otId)
      (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
  let m0 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot0).getD false
  let m1 := ((ideal.hcomAnd.hcom.bank sender).bits d.slot1).getD false
  have hEListEq : ∀ (τ : FullTape (otCap κ) κ) (br : Bool) (sl : ℕ),
      eOpenList (cap κ) κ otId (survSide κ (rdOf τ).cSBits (rdOf τ).cRBits 0)
        (fun k => (rdOf τ).deltaBits (pairIdx κ 0 k)) br sl =
      eOpenList (cap κ) κ otId surv0 delta0 br sl := fun τ br sl => by
    unfold eOpenList
    rw [blockASlots_rdOf_eq hInv1 hs hot (by unfold majWidth; omega) hd hCAll br τ]
  have hRealPt : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ s1 ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleDeliverD C (cap κ) κ sender otId slotC real.hyb)
          (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (deliverDStepReal (cap κ) κ sender otId slotC d dBit
          (senderBlockA κ (rdOf τ) dBit 0 ^^ m0) (senderBlockA κ (rdOf τ) (!dBit) 0 ^^ m1)
          real)) := by
    intro τ real
    have hPh : real.hyb.senderPhase sender otId = .waitD (rdOf τ) := by
      simp [real, realOf, realSenderPhase, hs, hph, rdOf]
    have hCondR : (decide (slotC < cap κ) &&
        (if (1 - sender) ∈ C then true else
          real.hyb.recvAnn sender otId == some ⟨slotC, d.slotOut⟩)) = true := by
      simpa [real, realOf, hAuthEq, r] using hCond
    have hB0d := realBank_blockASlots_xor hInv1 hs hot (j := 0) (by unfold majWidth; omega)
      hd hStage.1 hStage.2 hCAll dBit τ
    have hB0nd := realBank_blockASlots_xor hInv1 hs hot (j := 0) (by unfold majWidth; omega)
      hd hStage.1 hStage.2 hCAll (!dBit) τ
    have hBit0 : (real.hcom.hcom.bank sender).bits d.slot0 =
        (ideal.hcomAnd.hcom.bank sender).bits d.slot0 := by
      simp [real, realOf, realBank, hs, hSVal.1]
    have hBit1 : (real.hcom.hcom.bank sender).bits d.slot1 =
        (ideal.hcomAnd.hcom.bank sender).bits d.slot1 := by
      simp [real, realOf, realBank, hs, hSVal.2.1]
    have hAll0 : HComState.allCommitted (real.hcom.hcom.bank sender)
        (eOpenList (cap κ) κ otId surv0 delta0 dBit d.slot0) = true := by
      rw [← hEListEq τ dBit d.slot0]
      unfold eOpenList HComState.allCommitted
      rw [List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨hB0d.1, by simp [hBit0, hSVal.2.2.2.1]⟩
    have hAll1 : HComState.allCommitted (real.hcom.hcom.bank sender)
        (eOpenList (cap κ) κ otId surv0 delta0 (!dBit) d.slot1) = true := by
      rw [← hEListEq τ (!dBit) d.slot1]
      unfold eOpenList HComState.allCommitted
      rw [List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨hB0nd.1, by simp [hBit1, hSVal.2.2.2.2]⟩
    have hXor0 : xorBits (real.hcom.hcom.bank sender).bits
        (eOpenList (cap κ) κ otId surv0 delta0 dBit d.slot0) =
        (senderBlockA κ (rdOf τ) dBit 0 ^^ m0) := by
      rw [← hEListEq τ dBit d.slot0]
      unfold eOpenList
      rw [xorBits_append, hB0d.2]
      simp [xorBits, hBit0, m0, rdOf]
    have hXor1 : xorBits (real.hcom.hcom.bank sender).bits
        (eOpenList (cap κ) κ otId surv0 delta0 (!dBit) d.slot1) =
        (senderBlockA κ (rdOf τ) (!dBit) 0 ^^ m1) := by
      rw [← hEListEq τ (!dBit) d.slot1]
      unfold eOpenList
      rw [xorBits_append, hB0nd.2]
      simp [xorBits, hBit1, m1, rdOf]
    have hQ1 := realBank_sender_queryCommit_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
      (sim := s1) (ideal := ideal) (track := track) (sender := sender) slotC τ
    have hQ2 := realBank_sender_queryOpen_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
      (sim := s1) (ideal := ideal) (track := track) (sender := sender)
      (dOpenList_not_user (cap κ) κ otId slotC) τ
    have hNoAb : (some (HComAndOutput.committed slotC) == some .aborted ||
        some (HComAndOutput.openedLin (dOpenList (cap κ) κ otId slotC) dBit) == some .aborted) =
        false := rfl
    simp only [handleDeliverD, hPh, show (rdOf τ).slotOut = d.slotOut from rfl,
      show (rdOf τ).slot0 = d.slot0 from rfl, show (rdOf τ).slot1 = d.slot1 from rfl, hCondR,
      ↓reduceIte, ProbOracleComp.runWith_bind, realSubOracle_qHCom hs, real, hQ1, hQ2, hDel.1,
      hDel.2, hdBit, Option.map_some, hNoAb, Bool.false_eq_true, PMF.pure_bind,
      hEListEq τ dBit d.slot0, hEListEq τ (!dBit) d.slot1, ProbOracleComp.runWith_pure,
      PMF.pure_map]
    congr 1
    congr 1
    unfold HComState.allCommitted at hAll0 hAll1
    dsimp only [real] at hPh hAll0 hAll1 hXor0 hXor1
    dsimp only [deliverDStepReal, HComAndState.stepInput, HCom2State.stepInput,
      HComState.stepSender, HComState.allCommitted]
    simp only [hPh, Function.update_self, hAll0, hAll1, hXor0, hXor1, ↓reduceIte,
      Function.update_idem, show (rdOf τ).b0 = m0 from rfl, show (rdOf τ).b1 = m1 from rfl]
    rfl
  simp_rw [hRealPt]
  have hPiv0Form : ∀ (br : Bool) (hbr : (if (1 - sender) ∈ C then
      br == !((s1.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
      else true) = true) (τ : FullTape (otCap κ) κ),
      (senderBlockA κ (rdOf τ) br 0 ^^ (if br == dBit then m0 else m1)) =
        ((lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨pRot0, hpRot0Lt⟩
          ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ br)).get τ ^^
          (blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0 br ^^
            (if br == dBit then m0 else m1))) := by
    intro br hbr τ
    rw [senderBlockA_real_eq hInv1 hs hot (j := 0) (by unfold majWidth; omega)
        hd hStage.1 hCAll br τ,
      effBlockA_pivot_eq (j := 0) (by unfold majWidth; omega) hk0 hPiv0 hbr]
    simp only [↓reduceIte, block0Val, hEF, Bool.false_eq_true, hPiv0]
    have hRawL : rawA s1 κ sender otId (getSlotTape τ sender otId) pRot0
        ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ br) =
        (lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨pRot0, hpRot0Lt⟩
          ((track sender otId).sDelta (pairIdx κ 0 k0) ^^ br)).get τ := by
      simp [rawA, pRot0, hNone0 br hbr, hpRot0Lt, lensA, getSlotTape, hot]
    rw [hRawL]
    exact Bool.xor_assoc ..
  have hM0Indep : ∀ (br β' v : Bool) (τ : FullTape (otCap κ) κ),
      (blockOthers C κ sender otId s1 (track sender otId)
          (getSlotTape ((lensA sender ⟨otId, hot⟩ ⟨pRot0, hpRot0Lt⟩ β').set τ v) sender otId)
          0 br ^^ (if br == dBit then m0 else m1)) =
      (blockOthers C κ sender otId s1 (track sender otId) (getSlotTape τ sender otId) 0 br ^^
        (if br == dBit then m0 else m1)) := fun br β' v τ =>
    congrArg (· ^^ (if br == dBit then m0 else m1))
      (blockOthers_congr_rawA rfl (fun _ _ => rfl) (fun _ _ => rfl) fun k hk hne =>
        rawA_lensA_ne (ot := ⟨otId, hot⟩) (r₁ := ⟨pRot0, hpRot0Lt⟩)
          (Or.inl (rotIdx_ne_of_idx_ne hk hk0 fun h =>
            hne (hPiv0.trans (congrArg some h.symm)))) v τ)
  dsimp only [simComp]
  by_cases hrC : (1 - sender) ∈ C
  · simp only [r, hrC, ↓reduceIte]
    exact midKernel_deliverD_waitD_corrupt hInv1 hs hrC hot hSlotC hph hDel.1 hdBit hk0 hPiv0
      hNone0 hPiv0Form hM0Indep
  · simp only [r, hrC, ↓reduceIte]
    exact midKernel_deliverD_waitD_honest hInv1 hs hrC hot hph hdBit hk0 hPiv0 hNone0 hPiv0Form
      hM0Indep

/-- Exact `0`-error single-step `midKernel` intertwining on outer `deliverD` queries. -/
private theorem midKernel_step_deliverD (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId slotC : ℕ) (sim : ComOTSimState) (ideal : ComOTState)
    (track : MidTrack) (hInv : GoodInv C cap otCap κ sim ideal track) :
    (midKernel cap otCap κ C (.good sim ideal track)).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle (.inr (.inr (.outer (.deliverD sender otId
            slotC))))).run s₁)) =
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
          (.inr (.inr (.outer (.deliverD sender otId slotC))))).run (.good sim ideal track))).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  refine midKernel_outer_party_dispatch (.deliverD sender otId slotC) sender sender otId
    (.good sim ideal track) hInv
    (handleDeliverD C (cap κ) κ sender otId slotC)
    (simHandleDeliverD C (cap κ) (otCap κ) κ sender otId slotC)
    (fun _ => rfl) (fun _ => rfl)
    (fun sim track hs => by simp [updateTrack, hs])
    fun sim ideal track hInv hs s1 hSyncRun hInv1 _ _ hAnnR => ?_
  have hTrSync : ∀ s', updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.deliverD sender otId slotC))) sim s' track =
      updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.deliverD sender otId slotC))) s1 s' track := fun s' =>
    updateTrack_simSyncOT_eq hInv hSyncRun (.deliverD sender otId slotC)
      (Or.inr (Or.inr (Or.inl ⟨slotC, rfl⟩)))
  simp_rw [hTrSync]
  let rBank := s1.simHCom.hcom.bank (1 - sender)
  let ld := dOpenList (cap κ) κ otId slotC
  by_cases hW : ∃ d, s1.simSender sender otId = .waitD d
  · obtain ⟨d, hph⟩ := hW
    simp only [simHandleDeliverD, ProbOracleComp.runWith_bind, hSyncRun, PMF.pure_bind, hph]
    have hot : otId < otCap κ := by
      by_contra hge
      have ho := (hInv1.outOfRangeIdle sender otId (by omega)).1
      rw [hph] at ho
      cases ho
    have hAuthEq : (if (1 - sender) ∈ C then true else
        s1.simRecvAnn sender otId == some ⟨slotC, d.slotOut⟩) =
        (if (1 - sender) ∈ C then true else
          (if (1 - sender) ∈ C then none else (ideal.otSlots sender otId).recvSub) ==
            some ⟨slotC, d.slotOut⟩) := by
      by_cases hrC : (1 - sender) ∈ C
      · simp [hrC]
      · simp [hrC, hAnnR hrC hot]
    have hPhReal : ∀ τ,
        (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderPhase sender otId =
          .waitD (realSenderData C (cap κ) κ sender otId s1 ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) := fun τ => by
      simp [realOf, realSenderPhase, hs, hph]
    have hTrSelf : updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.deliverD sender otId slotC))) s1 s1 track = track := by
      simp [updateTrack, hph]
    by_cases hCond : (decide (slotC < cap κ) &&
        (if (1 - sender) ∈ C then true else
          s1.simRecvAnn sender otId == some ⟨slotC, d.slotOut⟩)) = true
    · simp only [hCond, ↓reduceIte]
      have hSlotC : slotC < cap κ := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        exact hCond.1
      have hCondR : ∀ τ, (decide (slotC < cap κ) && (if (1 - sender) ∈ C then true else
          (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvAnn sender otId ==
            some ⟨slotC, d.slotOut⟩)) = true := fun τ => by
        simpa [realOf, hAuthEq] using hCond
      have hQ1 := fun τ => realBank_sender_queryCommit_eq (C := C) (cap := cap) (otCap := otCap)
        (κ := κ) (sim := s1) (ideal := ideal) (track := track) (sender := sender) slotC τ
      have hQ2 := fun τ => realBank_sender_queryOpen_eq (C := C) (cap := cap) (otCap := otCap)
        (κ := κ) (sim := s1) (ideal := ideal) (track := track) (sender := sender)
        (dOpenList_not_user (cap κ) κ otId slotC) τ
      have hAbEq := check2_aborted_eq (d1 := rBank.comDelivered slotC)
        (d2 := rBank.openDelivered ld) (ab := rBank.aborted)
        (x1 := some (HComAndOutput.committed slotC))
        (x2 := (rBank.opened ld).map (HComAndOutput.openedLin ld))
        rfl (by cases rBank.opened ld <;> rfl)
      by_cases hAb : ((!rBank.comDelivered slotC && rBank.aborted) ||
          (!rBank.openDelivered ld && rBank.aborted)) = true
      · simp only [rBank, ld] at hAb hAbEq
        simp only [hAb, ↓reduceIte, runWith_sender_abort sender otId, PMF.pure_bind,
          ← PMF.bind_pure_comp, Function.comp_def,
          show updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.deliverD sender otId slotC))) s1
            (s1.setSender sender otId .aborted) track = track by
            simp [updateTrack, ComOTSimState.setSender]]
        refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
        simp only [handleDeliverD, hPhReal τ, realSenderData, hCondR τ, ↓reduceIte,
          ProbOracleComp.runWith_bind, realSubOracle_qHCom hs, hQ1 τ, hQ2 τ, hAbEq.trans hAb,
          PMF.pure_bind, ProbOracleComp.runWith_pure, realOf_sender_abort hs otId τ]
      · have hAbF : ((!rBank.comDelivered slotC && rBank.aborted) ||
            (!rBank.openDelivered ld && rBank.aborted)) = false := Bool.eq_false_iff.mpr hAb
        simp only [rBank, ld] at hAbF hAbEq
        simp only [hAbF, Bool.false_eq_true, ↓reduceIte]
        by_cases hDel : (rBank.comDelivered slotC && rBank.openDelivered ld) = true
        · simp only [rBank, ld] at hDel
          simp only [hDel, ↓reduceIte]
          simp only [Bool.and_eq_true] at hDel
          cases hdBit : (s1.simHCom.hcom.bank (1 - sender)).opened ld with
          | none =>
            simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp,
              Function.comp_def, hTrSelf]
            refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
            have hNoAb : (some (HComAndOutput.committed slotC) == some .aborted ||
                (none : Option HComAndOutput) == some .aborted) = false := rfl
            simp only [handleDeliverD, hPhReal τ, realSenderData, hCondR τ, ↓reduceIte,
              ProbOracleComp.runWith_bind, realSubOracle_qHCom hs, hQ1 τ, hQ2 τ, hDel.1, hDel.2,
              ld, hdBit, Option.map_none, hNoAb, Bool.false_eq_true, PMF.pure_bind,
              ProbOracleComp.runWith_pure]
          | some dBit =>
            exact midKernel_deliverD_waitD_open hInv1 hs hot hSlotC hph hAuthEq hCond hDel hdBit
        · have hDelF : (rBank.comDelivered slotC && rBank.openDelivered ld) = false :=
            Bool.eq_false_iff.mpr hDel
          simp only [rBank, ld] at hDelF
          simp only [hDelF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def, hTrSelf]
          refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
          simp only [handleDeliverD, hPhReal τ, realSenderData, hCondR τ, ↓reduceIte,
            ProbOracleComp.runWith_bind, realSubOracle_qHCom hs, hQ1 τ, hQ2 τ, hAbEq.trans hAbF,
            Bool.false_eq_true, PMF.pure_bind]
          cases h1 : (s1.simHCom.hcom.bank (1 - sender)).comDelivered slotC <;>
            cases h2 : (s1.simHCom.hcom.bank (1 - sender)).openDelivered
              (dOpenList (cap κ) κ otId slotC) <;>
            cases h3 : (s1.simHCom.hcom.bank (1 - sender)).aborted <;>
            simp_all [ProbOracleComp.runWith_pure]
    · have hCondF : (decide (slotC < cap κ) && (if (1 - sender) ∈ C then true else
          s1.simRecvAnn sender otId == some ⟨slotC, d.slotOut⟩)) = false :=
        Bool.eq_false_iff.mpr hCond
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def, hTrSelf]
      refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
      have hCondRF : (decide (slotC < cap κ) && (if (1 - sender) ∈ C then true else
          (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvAnn sender otId ==
            some ⟨slotC, d.slotOut⟩)) = false := by
        simpa [realOf, hAuthEq] using hCondF
      simp only [handleDeliverD, hPhReal τ, realSenderData, hCondRF, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_bind]
  · have hNotW : ∀ d, s1.simSender sender otId ≠ .waitD d := fun d h => hW ⟨d, h⟩
    have hSimIdle : ProbOracleComp.runWith (idealPureOracle C)
        (simHandleDeliverD C (cap κ) (otCap κ) κ sender otId slotC sim) ideal =
        PMF.pure ((.ack, s1), ideal) := by
      simp only [simHandleDeliverD, ProbOracleComp.runWith_bind, hSyncRun, PMF.pure_bind]
      cases hph : s1.simSender sender otId with
      | waitD d => exact (hNotW d hph).elim
      | _ => simp [ProbOracleComp.runWith_pure]
    rw [hSimIdle, PMF.pure_bind]
    erw [← PMF.bind_pure_comp]
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.deliverD sender otId slotC))) s1 s1 track = track := by
      unfold updateTrack
      simp only [hs, not_false_eq_true, true_and]
      split_ifs with hot
      · cases hph : s1.simSender sender otId with
        | waitD d => exact (hNotW d hph).elim
        | _ => simp
      · rfl
    rw [hTrEq]
    refine congrArg (PMF.bind _ ·) (funext fun τ => ?_)
    have hNotRealW : ∀ rd,
        (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderPhase sender otId ≠
          .waitD rd := fun rd h => by
      cases hph : s1.simSender sender otId with
      | waitD d => exact hNotW d hph
      | _ =>
        cases hsub : (ideal.otSlots sender otId).senderSub <;>
          simp [realOf, realSenderPhase, hs, hph, hsub] at h
    have hRealIdle : ProbOracleComp.runWith (realSubOracle C)
        (handleDeliverD C (cap κ) κ sender otId slotC
          (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb)
        ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom,
          (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).fot) =
        PMF.pure ((.ack, (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb),
          (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom,
          (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).fot) := by
      simp only [handleDeliverD]
      cases hRPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderPhase sender otId
        with
      | waitD rd => exact (hNotRealW rd hRPh).elim
      | _ => simp [ProbOracleComp.runWith_pure]
    rw [hRealIdle, PMF.pure_map]
    rfl

end Cslib.Crypto.Protocols.UC
