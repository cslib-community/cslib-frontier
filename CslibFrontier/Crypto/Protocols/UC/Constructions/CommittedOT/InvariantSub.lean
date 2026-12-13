/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantHCom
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
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Invariant Preservation: Dynamic `fot Bool` Subroutines and Non-Outer Queries

This internal proof-support module proves preservation of `GoodInv` under slot-`1`/`2` dynamic
`fot Bool` subroutine queries (`runWith_simHandleFotSub`), and combines it with `midInv_step_inl`,
`midInv_step_inr_inl`, and `runWith_simHandleHComSub` into `midInv_step_nonOuter`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Slot-`1`/`2` `setABit` preservation -/

private theorem OTMessages.select_setBranch_self (m : OTMessages Bool) (β v : Bool) :
    (m.setBranch β v).select β = v := by
  cases β <;> rfl

private theorem simBlockABranch_setABit_eq {C : Finset (Fin 2)} {c oc κ : ℕ} {dir : Fin 2}
    {otId rIdx : ℕ} {β v : Bool} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS0 : SenderSlotInv C c oc κ dir otId sim ideal track) (hCorR : (1 - dir) ∈ C)
    (hNone : sim.simABits dir otId rIdx β = none)
    {d : SimSenderData} (hd : (sim.simSender dir otId).data? = some d)
    (h5 : 5 ≤ (sim.simSender dir otId).stage) (hCoin : (track dir otId).sOpenedCoin = numPairs κ)
    {j : ℕ} (hj : j < majWidth κ) :
    simBlockABranch c κ dir otId j d (sim.setABit dir otId rIdx β v) =
      simBlockABranch c κ dir otId j d sim := by
  obtain ⟨hCS, hCR, _⟩ := hS0.trackDataMatch d hd
  unfold simBlockABranch; refine xorRange_congr fun k hk => ?_
  have hpIdx : pairIdx κ j k < numPairs κ := pairIdx_lt hj hk
  have hcsEq : d.cSBits (pairIdx κ j k) = (track dir otId).sCS (pairIdx κ j k) :=
    hCS _ (hCoin ▸ hpIdx)
  have hcrEq : d.cRBits (pairIdx κ j k) = (track dir otId).sCR (pairIdx κ j k) := by
    refine hCR (pairIdx κ j k) ?_
    revert h5; cases sim.simSender dir otId <;> simp [SimSenderPhase.stage, hpIdx]
  have hT := hS0.corruptRecvCoinOpenTrack hCorR (pairIdx κ j k) (hCoin ▸ hpIdx)
  have hdiv : pairIdx κ j k / privRep κ = j := congrArg Prod.fst (decodePair_pairIdx hk)
  have hmod : pairIdx κ j k % privRep κ = k := congrArg Prod.snd (decodePair_pairIdx hk)
  have hSome : (sim.simABits dir otId (rotIdx κ j k (survSide κ d.cSBits d.cRBits j k))
      (((sim.simHCom.hcom.bank (1 - dir)).bits
        (bSlot c κ otId j k (survSide κ d.cSBits d.cRBits j k))).getD false)).isSome = true := by
    dsimp only [decodePair] at hT
    simpa only [survSide, hcsEq, hcrEq, hdiv, hmod] using hT.2.2.1
  dsimp only [ComOTSimState.setABit]
  by_cases h1 : rotIdx κ j k (survSide κ d.cSBits d.cRBits j k) = rIdx ∧
      ((sim.simHCom.hcom.bank (1 - dir)).bits
        (bSlot c κ otId j k (survSide κ d.cSBits d.cRBits j k))).getD false = β
  · rcases h1 with ⟨h1, h2⟩; rw [h1, h2, hNone] at hSome; cases hSome
  · rw [Function.update_self, Function.update_self]
    by_cases hr' : rotIdx κ j k (survSide κ d.cSBits d.cRBits j k) = rIdx
    · rw [hr', Function.update_self, Function.update_of_ne (fun hb => h1 ⟨hr', hb⟩)]
    · rw [Function.update_of_ne hr']

private theorem goodInv_fotSub_setABit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {dir : Fin 2} (hdir : dir ∉ C)
    (hCorR : (1 - dir) ∈ C) {sid : ComOTSid}
    (hot : sid.otId < otCap κ) (_hj : sid.block < majWidth κ) (hk : sid.idx < privRep κ)
    {β : Bool} (hSMs : ((sim.simFOT dir sid).getD {}).senderMsgs.isSome = true)
    (hRC : ((sim.simFOT dir sid).getD {}).receiverChoice = some β)
    (hNone : sim.simABits dir sid.otId (rotIdx κ sid.block sid.idx sid.side) β = none) (v : Bool) :
    GoodInv C cap otCap κ
      (sim.setABit dir sid.otId (rotIdx κ sid.block sid.idx sid.side) β v) ideal track := by
  have hAB_other : ∀ s ot r b,
      ¬(s = dir ∧ ot = sid.otId ∧ r = rotIdx κ sid.block sid.idx sid.side ∧ b = β) →
      (sim.setABit dir sid.otId (rotIdx κ sid.block sid.idx sid.side) β v).simABits s ot r b =
        sim.simABits s ot r b := fun s ot r b hne =>
    setABit_ne sim dir s sid.otId ot (rotIdx κ sid.block sid.idx sid.side) r β b v (by tauto)
  have hAB_ext : ∀ s ot r b, (sim.simABits s ot r b).isSome = true →
      (sim.setABit dir sid.otId (rotIdx κ sid.block sid.idx sid.side) β v).simABits s ot r b =
        sim.simABits s ot r b := fun s ot r b hs =>
    hAB_other s ot r b fun ⟨h1, h2, h3, h4⟩ => by
      subst h1
      subst h2
      subst h3
      subst h4
      simp [hNone] at hs
  have hAB_ne : ∀ s ot, s ≠ dir ∨ ot ≠ sid.otId →
      (sim.setABit dir sid.otId (rotIdx κ sid.block sid.idx sid.side) β v).simABits s ot =
        sim.simABits s ot :=
    fun s ot hne => funext fun r => funext fun b => hAB_other s ot r b (by tauto)
  have hHCom : (sim.setABit dir sid.otId (rotIdx κ sid.block sid.idx sid.side) β v).simHCom =
      sim.simHCom := rfl
  have hS0 := hInv.senderSlot dir hdir sid.otId hot
  refine
    { otCapEq := hInv.otCapEq
      bankRel := fun q => (hInv.bankRel q).congr rfl rfl rfl rfl rfl rfl
      fotRel :=
        { hInv.fotRel with
          corruptRecvDeliveredABit := fun d' hd' hC' sid' h1 h2 h3 msgs β' hDel hSM hRC' => by
            have hOld := hInv.fotRel.corruptRecvDeliveredABit d' hd' hC' sid' h1 h2 h3 msgs β' hDel
              hSM hRC'
            rw [hAB_ext d' sid'.otId _ β' (by simp [hOld])]
            exact hOld
          simABitsKnown := fun d' hd' ot' hot' j' hj' k' hk' side' β' hSome => by
            by_cases h1 : d' = dir ∧ ot' = sid.otId ∧
                rotIdx κ j' k' side' = rotIdx κ sid.block sid.idx sid.side ∧ β' = β
            · rcases h1 with ⟨rfl, rfl, hrot, rfl⟩
              have hdec := congrArg (decodeRot κ) hrot
              rw [decodeRot_rotIdx hk', decodeRot_rotIdx hk] at hdec
              cases hdec
              exact Or.inl ⟨hCorR, hSMs, hRC⟩
            · rw [hAB_other d' ot' (rotIdx κ j' k' side') β' h1] at hSome
              exact hInv.fotRel.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β' hSome }
      senderSlot := fun s hs ot hot' => by
        by_cases hEq : s = dir ∧ ot = sid.otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact
            { hS0 with
              waitFinalMatch := fun d sl e0 e1 hph => by
                change sim.simSender s sid.otId = .waitFinal d sl e0 e1 at hph
                have hw := hS0.waitFinalMatch d sl e0 e1 hph
                refine ⟨hw.1, hw.2.1, hw.2.2.1, fun hC => ?_, fun hNC => absurd hCorR hNC⟩
                have hCoin : (track s sid.otId).sOpenedCoin = numPairs κ := by
                  simpa [hph] using hS0.sOpenedCoinEq
                have hBA := simBlockABranch_setABit_eq hS0 hCorR hNone (d := d)
                  (by simp [hph, SimSenderPhase.data?]) (by simp [hph, SimSenderPhase.stage]) hCoin
                  (j := 0) (by unfold majWidth; omega) (v := v)
                simpa only [hHCom, hBA] using hw.2.2.2.1 hC
              rFailedAnyWitness := fun hC hFail => by
                obtain ⟨pIdx, hpIdx, hNe⟩ := hS0.rFailedAnyWitness hC hFail
                have hT := hS0.corruptRecvCoinOpenTrack hC pIdx hpIdx
                refine ⟨pIdx, hpIdx, ?_⟩
                dsimp only [decodePair] at hT hNe ⊢
                simp only [hHCom]
                have hbA : (sim.simABits s sid.otId
                    (rotIdx κ (pIdx / privRep κ) (pIdx % privRep κ)
                      ((track s sid.otId).sCS pIdx ^^ (track s sid.otId).sCR pIdx))
                    (((sim.simHCom.hcom.bank (1 - s)).bits
                      (bSlot (cap κ) κ sid.otId (pIdx / privRep κ) (pIdx % privRep κ)
                        ((track s sid.otId).sCS pIdx ^^ (track s sid.otId).sCR pIdx))).getD
                      false)).isSome = true := by
                  cases ((sim.simHCom.hcom.bank (1 - s)).bits
                    (bSlot (cap κ) κ sid.otId (pIdx / privRep κ) (pIdx % privRep κ)
                      ((track s sid.otId).sCS pIdx ^^ (track s sid.otId).sCR pIdx))).getD false <;>
                    [exact hT.1; exact hT.2.1]
                rw [hAB_ext _ _ _ _ hbA]
                exact hNe
              corruptRecvCoinOpenTrack := fun hC pIdx hpIdx => by
                obtain ⟨h1, h2, h3, h4, h5⟩ := hS0.corruptRecvCoinOpenTrack hC pIdx hpIdx
                dsimp only [decodePair] at h1 h2 h3 h4 h5 ⊢
                simp only [hHCom]
                have hbA : (sim.simABits s sid.otId
                    (rotIdx κ (pIdx / privRep κ) (pIdx % privRep κ)
                      ((track s sid.otId).sCS pIdx ^^ (track s sid.otId).sCR pIdx))
                    (((sim.simHCom.hcom.bank (1 - s)).bits
                      (bSlot (cap κ) κ sid.otId (pIdx / privRep κ) (pIdx % privRep κ)
                        ((track s sid.otId).sCS pIdx ^^ (track s sid.otId).sCR pIdx))).getD
                      false)).isSome = true := by
                  cases ((sim.simHCom.hcom.bank (1 - s)).bits
                    (bSlot (cap κ) κ sid.otId (pIdx / privRep κ) (pIdx % privRep κ)
                      ((track s sid.otId).sCS pIdx ^^ (track s sid.otId).sCR pIdx))).getD false <;>
                    [exact h1; exact h2]
                exact ⟨by rw [hAB_ext _ _ _ _ h1]; exact h1, by rw [hAB_ext _ _ _ _ h2]; exact h2,
                  by simpa only [hAB_ext _ _ _ _ h3] using h3,
                  fun hnf => by simpa only [hAB_ext _ _ _ _ hbA] using h4 hnf,
                  fun hgb => by
                    rw [hAB_ext _ _ _ _ h3]
                    exact h5 hgb⟩
              corruptRecvAudPassed := fun hC pIdx hpIdx hSt => by
                have hOld := hS0.corruptRecvAudPassed hC pIdx hpIdx hSt
                dsimp only [decodePair] at hOld ⊢
                simp only [hHCom]
                rw [hAB_ext _ _ _ _ (by simp [hOld])]
                exact hOld
              corruptRecvAlignMatch := fun hC d hd j hj1 hj2 => by
                change (sim.simSender s sid.otId).data? = some d at hd
                have hAl := hS0.sOpenedAlignEq
                have hC0 := hS0.sOpenedCoinEq
                have h5 : 5 ≤ (sim.simSender s sid.otId).stage ∧
                    (track s sid.otId).sOpenedCoin = numPairs κ := by
                  cases hph : sim.simSender s sid.otId <;>
                    simp only [hph, SimSenderPhase.data?, SimSenderPhase.stage] at hAl hC0 hd ⊢ <;>
                    first | exact ⟨by omega, hC0⟩ | (exfalso; omega) | cases hd
                have hjLt : j < majWidth κ := lt_of_lt_of_le hj2 (sOpenedAlign_le hS0)
                have hBAj := simBlockABranch_setABit_eq hS0 hCorR hNone (d := d) hd h5.1 h5.2
                  (j := j) hjLt (v := v)
                have hBA0 := simBlockABranch_setABit_eq hS0 hCorR hNone (d := d) hd h5.1 h5.2
                  (j := 0) (by unfold majWidth; omega) (v := v)
                simpa only [hHCom, hBAj, hBA0] using
                  hS0.corruptRecvAlignMatch hC d hd j hj1 hj2
              honestAudOpened := fun hNC => absurd hCorR hNC }
        · exact (hInv.senderSlot s hs ot hot').of_bank_monotone rfl rfl rfl (hAB_ne s ot (by tauto))
            (fun _ _ _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ _ _ ho => ho) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs hC hot' hPast)
      recvSlot := fun s hr ot hot' =>
        (hInv.recvSlot s hr ot hot').of_bank_monotone rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl rfl
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ ho => ho) (fun _ _ => rfl) (fun _ _ hy => hy)
      corruptSenderIdle := hInv.corruptSenderIdle
      corruptRecvIdle := hInv.corruptRecvIdle, outOfRangeIdle := hInv.outOfRangeIdle }

/-! ### Slot-`1`/`2` `setFOT` preservation -/

private theorem goodInv_fotSub_setFOT {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (dir : Fin 2) (sid : ComOTSid)
    (st' : OTState Bool)
    (hDelAb : st'.delivered = true → st'.aborted = false)
    (hDelBoth : st'.delivered = true →
      st'.senderMsgs.isSome = true ∧ st'.receiverChoice.isSome = true)
    (hSM_eq : dir ∉ C → st'.senderMsgs.isSome = ((sim.simFOT dir sid).getD {}).senderMsgs.isSome ∧
      (st'.senderMsgs = none ↔ ((sim.simFOT dir sid).getD {}).senderMsgs = none))
    (hSM_cor : dir ∈ C → ((sim.simFOT dir sid).getD {}).senderMsgs.isSome = true →
      st'.senderMsgs = ((sim.simFOT dir sid).getD {}).senderMsgs)
    (hSM_hon_both : dir ∉ C → (1 - dir) ∉ C →
      st'.senderMsgs = ((sim.simFOT dir sid).getD {}).senderMsgs)
    (hRC_hon : (1 - dir) ∉ C →
      st'.receiverChoice = ((sim.simFOT dir sid).getD {}).receiverChoice)
    (hRC_cor : (1 - dir) ∈ C → ((sim.simFOT dir sid).getD {}).receiverChoice.isSome = true →
      st'.receiverChoice = ((sim.simFOT dir sid).getD {}).receiverChoice)
    (hCorDel : dir ∉ C → (1 - dir) ∈ C →
      sid.otId < otCap κ → sid.block < majWidth κ → sid.idx < privRep κ →
      ∀ msgs β, st'.delivered = true → st'.senderMsgs = some msgs → st'.receiverChoice = some β →
        sim.simABits dir sid.otId (rotIdx κ sid.block sid.idx sid.side) β = some (msgs.select β)) :
    GoodInv C cap otCap κ (sim.setFOT dir sid st') ideal track := by
  have hFOT_ne : ∀ d' sid', d' ≠ dir ∨ sid' ≠ sid →
      (sim.setFOT dir sid st').simFOT d' sid' = sim.simFOT d' sid' :=
    fun d' sid' hne => by
      dsimp only [ComOTSimState.setFOT]
      exact update₂_of_ne sim.simFOT dir d' sid sid' _ hne
  have hFOT_self : ((sim.setFOT dir sid st').simFOT dir sid).getD {} = st' := by
    dsimp only [ComOTSimState.setFOT]
    rw [Function.update_self, Function.update_self]
    rfl
  refine
    { otCapEq := hInv.otCapEq
      bankRel := fun q => (hInv.bankRel q).congr rfl rfl rfl rfl rfl rfl
      fotRel :=
        { delNotAborted := fun d' sid' hDel => by
            by_cases hEq : d' = dir ∧ sid' = sid
            · rcases hEq with ⟨rfl, rfl⟩
              rw [hFOT_self] at hDel ⊢
              exact hDelAb hDel
            · rw [hFOT_ne d' sid' (not_and_or.mp hEq)] at hDel ⊢
              exact hInv.fotRel.delNotAborted d' sid' hDel
          delHasBoth := fun d' sid' hDel => by
            by_cases hEq : d' = dir ∧ sid' = sid
            · rcases hEq with ⟨rfl, rfl⟩
              rw [hFOT_self] at hDel ⊢
              exact hDelBoth hDel
            · rw [hFOT_ne d' sid' (not_and_or.mp hEq)] at hDel ⊢
              exact hInv.fotRel.delHasBoth d' sid' hDel
          honestSenderInRange := fun d' hd' sid' h1 h2 h3 hab => by
            by_cases hEq : d' = dir ∧ sid' = sid
            · rcases hEq with ⟨rfl, rfl⟩
              rw [hFOT_self, (hSM_eq hd').1]
              exact hInv.fotRel.honestSenderInRange d' hd' sid' h1 h2 h3 hab
            · rw [hFOT_ne d' sid' (not_and_or.mp hEq)]
              exact hInv.fotRel.honestSenderInRange d' hd' sid' h1 h2 h3 hab
          honestSenderOutOfRange := fun d' hd' sid' hOut => by
            by_cases hEq : d' = dir ∧ sid' = sid
            · rcases hEq with ⟨rfl, rfl⟩
              rw [hFOT_self, (hSM_eq hd').2]
              exact hInv.fotRel.honestSenderOutOfRange d' hd' sid' hOut
            · rw [hFOT_ne d' sid' (not_and_or.mp hEq)]
              exact hInv.fotRel.honestSenderOutOfRange d' hd' sid' hOut
          honestRecvInRange := fun d' hd' sid' h1 h2 h3 hab => by
            by_cases hEq : d' = dir ∧ sid' = sid
            · rcases hEq with ⟨rfl, rfl⟩
              have hOld := hInv.fotRel.honestRecvInRange d' hd' sid' h1 h2 h3 hab
              exact ⟨by rw [hFOT_self, hRC_hon hd']; exact hOld.1,
                fun _ => by
                  dsimp only [ComOTSimState.setFOT]
                  rw [Function.update_self, Function.update_self]
                  rfl⟩
            · rw [hFOT_ne d' sid' (not_and_or.mp hEq)]
              exact hInv.fotRel.honestRecvInRange d' hd' sid' h1 h2 h3 hab
          honestRecvOutOfRange := fun d' hd' sid' hOut => by
            by_cases hEq : d' = dir ∧ sid' = sid
            · rcases hEq with ⟨rfl, rfl⟩
              rw [hFOT_self, hRC_hon hd']
              exact hInv.fotRel.honestRecvOutOfRange d' hd' sid' hOut
            · rw [hFOT_ne d' sid' (not_and_or.mp hEq)]
              exact hInv.fotRel.honestRecvOutOfRange d' hd' sid' hOut
          corruptRecvDeliveredABit := fun d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC => by
            by_cases hEq : d' = dir ∧ sid' = sid
            · rcases hEq with ⟨rfl, rfl⟩
              rw [hFOT_self] at hDel hSM hRC
              exact hCorDel hd' hC' h1 h2 h3 msgs β hDel hSM hRC
            · rw [hFOT_ne d' sid' (not_and_or.mp hEq)] at hDel hSM hRC
              exact hInv.fotRel.corruptRecvDeliveredABit d' hd' hC' sid' h1 h2 h3 msgs β hDel
                hSM hRC
          simABitsKnown := fun d' hd' ot' hot' j' hj' k' hk' side' β hSome => by
            rcases hInv.fotRel.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β hSome with
              ⟨hC', hSM', hRC⟩ | h2
            · refine Or.inl ⟨hC', ?_, ?_⟩
              · by_cases hEq : d' = dir ∧ (⟨ot', j', k', side'⟩ : ComOTSid) = sid
                · rcases hEq with ⟨rfl, rfl⟩
                  rw [hFOT_self, (hSM_eq hd').1]
                  exact hSM'
                · rw [hFOT_ne d' _ (not_and_or.mp hEq)]
                  exact hSM'
              · by_cases hEq : d' = dir ∧ (⟨ot', j', k', side'⟩ : ComOTSid) = sid
                · rcases hEq with ⟨rfl, rfl⟩
                  rw [hFOT_self, hRC_cor hC' (by simp [hRC])]
                  exact hRC
                · rw [hFOT_ne d' _ (not_and_or.mp hEq)]
                  exact hRC
            · exact Or.inr h2 }
      senderSlot := fun s hs ot hot => by
        have hS0 := hInv.senderSlot s hs ot hot
        exact
          { hS0 with
            pivotValid := fun hC j hj k hk => by
              obtain ⟨hkLt, hpLt, hSafe⟩ := hS0.pivotValid hC j hj k hk
              refine ⟨hkLt, hpLt, ?_⟩
              unfold recvSideSafe at hSafe ⊢
              dsimp only at hSafe ⊢
              by_cases hEq : s = dir ∧ (⟨ot, j, k, trSurv κ (track s ot) j k⟩ : ComOTSid) = sid
              · rcases hEq with ⟨rfl, rfl⟩
                have hRCSome : ((sim.simFOT s ⟨ot, j, k,
                    trSurv κ (track s ot) j k⟩).getD {}).receiverChoice.isSome = true := by
                  simp only [beq_iff_eq] at hSafe
                  simp [hSafe]
                rw [hFOT_self, hRC_cor hC hRCSome]
                exact hSafe
              · rw [hFOT_ne s _ (not_and_or.mp hEq)]
                exact hSafe }
      recvSlot := fun s hr ot hot =>
        (hInv.recvSlot s hr ot hot).of_bank_monotone rfl rfl rfl rfl (fun j k side hsm => by
          by_cases hEq : s = dir ∧ (⟨ot, j, k, side⟩ : ComOTSid) = sid
          · rcases hEq with ⟨rfl, rfl⟩
            rw [hFOT_self]
            by_cases hsC : s ∈ C
            · exact hSM_cor hsC hsm
            · exact hSM_hon_both hsC hr
          · rw [hFOT_ne s _ (not_and_or.mp hEq)]) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ _ ho => ho) (fun _ _ => rfl) (fun _ _ hy => hy)
      corruptSenderIdle := hInv.corruptSenderIdle, corruptRecvIdle := hInv.corruptRecvIdle
      outOfRangeIdle := hInv.outOfRangeIdle }

/-! ### Slot-`1`/`2` subroutine handler preservation -/

private theorem goodInv_fotSub_corruptInput {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (dir : Fin 2) (sid : ComOTSid)
    {i : Fin 2} (hi : i ∈ C) (x : OTInput Bool) :
    GoodInv C cap otCap κ
      (sim.setFOT dir sid (dirFotStepInput dir i x ((sim.simFOT dir sid).getD {})).2)
      ideal track := by
  set st := (sim.simFOT dir sid).getD {}
  have hUnch : ∀ st', st' = st → GoodInv C cap otCap κ (sim.setFOT dir sid st') ideal track :=
    fun st' h => by
      rw [h]; exact goodInv_fotSub_setFOT hInv dir sid st (hInv.fotRel.delNotAborted dir sid)
        (hInv.fotRel.delHasBoth dir sid) (fun _ => ⟨rfl, Iff.rfl⟩) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun h1 h2 h3 h4 h5 => hInv.fotRel.corruptRecvDeliveredABit dir h1 h2 sid h3 h4 h5)
  unfold dirFotStepInput
  by_cases hid : i = dir
  · subst hid; simp only [↓reduceIte]
    cases x with
    | send msgs =>
      by_cases hn : st.senderMsgs.isNone = true
      · simp only [hn, ↓reduceIte]
        have hNotDel : st.delivered = false := Bool.eq_false_iff.mpr fun hd => by
          have := (hInv.fotRel.delHasBoth i sid hd).1
          rw [Option.isNone_iff_eq_none.mp hn] at this; cases this
        exact goodInv_fotSub_setFOT hInv i sid { st with senderMsgs := some msgs }
          (fun h => by simp [hNotDel] at h) (fun h => by simp [hNotDel] at h)
          (fun hNC => absurd hi hNC)
          (fun _ hsm => by rw [Option.isNone_iff_eq_none.mp hn] at hsm; cases hsm)
          (fun hNC => absurd hi hNC) (fun _ => rfl) (fun _ _ => rfl)
          (fun hNC => absurd hi hNC)
      · exact hUnch _ (by simp [hn])
    | _ => exact hUnch _ rfl
  · simp only [hid, ↓reduceIte]
    have hCorR : (1 - dir) ∈ C := by
      have : i = 1 - dir := by fin_cases i <;> fin_cases dir <;> simp_all
      rwa [← this]
    cases x with
    | choose b =>
      by_cases hn : st.receiverChoice.isNone = true
      · simp only [hn, ↓reduceIte]
        have hNotDel : st.delivered = false := Bool.eq_false_iff.mpr fun hd => by
          have := (hInv.fotRel.delHasBoth dir sid hd).2
          rw [Option.isNone_iff_eq_none.mp hn] at this; cases this
        exact goodInv_fotSub_setFOT hInv dir sid { st with receiverChoice := some b }
          (fun h => by simp [hNotDel] at h) (fun h => by simp [hNotDel] at h)
          (fun _ => ⟨rfl, Iff.rfl⟩) (fun _ _ => rfl) (fun _ hNC => absurd hCorR hNC)
          (fun hNC => absurd hCorR hNC)
          (fun _ hrc => by rw [Option.isNone_iff_eq_none.mp hn] at hrc; cases hrc)
          (fun _ _ _ _ _ _ _ hd => by simp [hNotDel] at hd)
      · exact hUnch _ (by simp [hn])
    | _ => exact hUnch _ rfl

private theorem runWith_simHandleFotSub_deliver {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (dir : Fin 2) (sid : ComOTSid) :
    ∀ x ∈ (ProbOracleComp.runWith (idealPureOracle C)
        (simHandleFotSub C (otCap κ) κ dir (.inr (.sub sid (.inr .deliver))) sim) ideal).support,
      GoodInv C cap otCap κ x.fst.snd x.snd track := by
  rintro ⟨⟨_, sim'⟩, ideal'⟩ hx
  dsimp only [simHandleFotSub] at hx
  set st := (sim.simFOT dir sid).getD {}
  by_cases hReady : (st.senderMsgs.isSome && st.receiverChoice.isSome && !st.aborted) = true
  · simp only [hReady, ↓reduceIte] at hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hReady
    obtain ⟨⟨hSMs, hRCs⟩, hAbF⟩ := hReady
    by_cases hLazy : (!st.delivered && decide (dir ∉ C) && decide ((1 - dir) ∈ C) &&
        decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
        decide (sid.idx < privRep κ)) = true
    · simp only [hLazy, ↓reduceIte] at hx
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hLazy
      obtain ⟨⟨⟨⟨⟨_, hdir⟩, hCorR⟩, hot⟩, hj⟩, hk⟩ := hLazy
      obtain ⟨msgs, hMsgs⟩ := Option.isSome_iff_exists.mp hSMs
      obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hRCs
      simp only [hMsgs, hβ, ensureABit] at hx
      cases hAB : sim.simABits dir sid.otId (rotIdx κ sid.block sid.idx sid.side) β with
      | some v =>
        simp only [hAB, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        let st' : OTState Bool :=
          { st with senderMsgs := some (msgs.setBranch β v), receiverChoice := some β,
                    delivered := true }
        exact goodInv_fotSub_setFOT hInv dir sid st'
          (fun _ => hAbF) (fun _ => ⟨rfl, rfl⟩)
          (fun _ => ⟨by simp [st', st, hMsgs], by simp [st', st, hMsgs]⟩)
          (fun hC => absurd hC hdir) (fun _ hNC => absurd hCorR hNC)
          (fun hNC => absurd hCorR hNC) (fun _ _ => hβ.symm)
          (fun _ _ _ _ _ msgs' β' _ hSM' hRC' => by
            rw [Option.some.injEq] at hSM' hRC'
            subst hSM'; subst hRC'; rw [OTMessages.select_setBranch_self, hAB])
      | none =>
        simp only [hAB, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_pure, pmf_norm] at hx
        supp_cases hx with ⟨v, _, ⟨_, rfl⟩, rfl⟩
        have hInv1 := goodInv_fotSub_setABit hInv hdir hCorR hot hj hk hSMs hβ hAB v
        let st' : OTState Bool :=
          { st with senderMsgs := some (msgs.setBranch β v), receiverChoice := some β,
                    delivered := true }
        refine goodInv_fotSub_setFOT hInv1 dir sid st'
          (fun _ => hAbF) (fun _ => ⟨rfl, rfl⟩)
          (fun _ => ⟨by simp [st', ComOTSimState.setABit, st, hMsgs],
            by simp [st', ComOTSimState.setABit, st, hMsgs]⟩)
          (fun hC => absurd hC hdir) (fun _ hNC => absurd hCorR hNC)
          (fun hNC => absurd hCorR hNC) (fun _ _ => hβ.symm)
          (fun _ _ _ _ _ msgs' β' _ hSM' hRC' => by
            rw [Option.some.injEq] at hSM' hRC'
            subst hSM'; subst hRC'; rw [OTMessages.select_setBranch_self]
            dsimp only [ComOTSimState.setABit]
            rw [Function.update_self, Function.update_self, Function.update_self,
              Function.update_self])
    · simp only [hLazy, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      refine goodInv_fotSub_setFOT hInv dir sid { st with delivered := true }
        (fun _ => hAbF) (fun _ => ⟨hSMs, hRCs⟩) (fun _ => ⟨rfl, Iff.rfl⟩) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun hdir hCorR hot hj hk msgs β _ hSM hRC => ?_)
      have hDelT : st.delivered = true := by
        cases hd : st.delivered
        · exfalso; apply hLazy; simp [hd, hdir, hCorR, hot, hj, hk]
        · rfl
      exact hInv.fotRel.corruptRecvDeliveredABit dir hdir hCorR sid hot hj hk msgs β hDelT hSM hRC
  · simp only [hReady, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩
    exact goodInv_fotSub_setFOT hInv dir sid st (hInv.fotRel.delNotAborted dir sid)
      (hInv.fotRel.delHasBoth dir sid) (fun _ => ⟨rfl, Iff.rfl⟩) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun h1 h2 h3 h4 h5 => hInv.fotRel.corruptRecvDeliveredABit dir h1 h2 sid h3 h4 h5)

private theorem runWith_simHandleFotSub {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (dir : Fin 2)
    (sq : RoutedNetQ 2 (SubSessionInput ComOTSid (OTInput Bool))
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor))) :
    ∀ x ∈ (ProbOracleComp.runWith (idealPureOracle C)
        (simHandleFotSub C (otCap κ) κ dir sq sim) ideal).support,
      GoodInv C cap otCap κ x.fst.snd x.snd track := by
  rcases sq with _ | (_ | ⟨sid, subq⟩)
  · rintro ⟨⟨_, sim'⟩, ideal'⟩ hx
    simp only [simHandleFotSub, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv
  · rintro ⟨⟨_, sim'⟩, ideal'⟩ hx
    simp only [simHandleFotSub, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv
  · rcases subq with ⟨i, x⟩ | bq
    · rintro ⟨⟨_, sim'⟩, ideal'⟩ hx
      by_cases hi : i ∈ C
      · simp only [simHandleFotSub, hi, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact goodInv_fotSub_corruptInput hInv dir sid hi x
      · simp only [simHandleFotSub, hi, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        exact goodInv_fotSub_setFOT hInv dir sid ((sim.simFOT dir sid).getD {})
          (hInv.fotRel.delNotAborted dir sid) (hInv.fotRel.delHasBoth dir sid)
          (fun _ => ⟨rfl, Iff.rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          (fun _ _ => rfl)
          (fun h1 h2 h3 h4 h5 => hInv.fotRel.corruptRecvDeliveredABit dir h1 h2 sid h3 h4 h5)
    · cases bq with
      | deliver => exact runWith_simHandleFotSub_deliver hInv dir sid
      | query =>
        rintro ⟨⟨_, sim'⟩, ideal'⟩ hx
        simp only [simHandleFotSub, fotStepBackdoor, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        exact goodInv_fotSub_setFOT hInv dir sid ((sim.simFOT dir sid).getD {})
          (hInv.fotRel.delNotAborted dir sid) (hInv.fotRel.delHasBoth dir sid)
          (fun _ => ⟨rfl, Iff.rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          (fun _ _ => rfl)
          (fun h1 h2 h3 h4 h5 => hInv.fotRel.corruptRecvDeliveredABit dir h1 h2 sid h3 h4 h5)
      | abort =>
        rintro ⟨⟨_, sim'⟩, ideal'⟩ hx
        simp only [simHandleFotSub, fotStepBackdoor, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        set st := (sim.simFOT dir sid).getD {}
        by_cases hnd : (!st.delivered) = true
        · simp only [hnd, ↓reduceIte]
          have hdF : st.delivered = false := by simpa using hnd
          exact goodInv_fotSub_setFOT hInv dir sid { st with aborted := true }
            (fun h => by simp [hdF] at h) (fun h => by simp [hdF] at h)
            (fun _ => ⟨rfl, Iff.rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
            (fun _ _ => rfl) (fun _ _ _ _ _ _ _ h => by simp [hdF] at h)
        · simp only [hnd, Bool.false_eq_true, ↓reduceIte]
          exact goodInv_fotSub_setFOT hInv dir sid st (hInv.fotRel.delNotAborted dir sid)
            (hInv.fotRel.delHasBoth dir sid) (fun _ => ⟨rfl, Iff.rfl⟩) (fun _ _ => rfl)
            (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun h1 h2 h3 h4 h5 => hInv.fotRel.corruptRecvDeliveredABit dir h1 h2 sid h3 h4 h5)

/-! ### Combined non-outer invariant preservation (`midInv_step_nonOuter`) -/

private theorem midInv_step_sub_aux {R : Type} (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin 3) (sq : RoutedNetQ 2 (comOTSubIn j) (comOTSubNetQ j))
    (comp : ProbOracleComp FComOTRoutedSpec (R × ComOTSimState))
    (f : R → ComOTFullNetR) (sim : ComOTSimState) (ideal : ComOTState) (track : MidTrack)
    (hHandle : (((comOTSim cap otCap κ C).handle (.inr (.sub j sq))).run sim) =
      (fun p => (Sum.inr (f p.1), p.2)) <$> comp)
    (hPres : ∀ x ∈ (ProbOracleComp.runWith (idealPureOracle C) comp ideal).support,
      GoodInv C cap otCap κ x.fst.snd x.snd track)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
      (.inr (.inr (.sub j sq)))).run (MidState.good sim ideal track))).support) :
    midInv cap otCap κ C y.2 := by
  have hev : Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
      (.inr (.inr (.sub j sq)))).run (MidState.good sim ideal track)) =
      (ProbOracleComp.runWith (idealPureOracle C) comp ideal).bind fun x =>
        PMF.pure (Sum.inr (f x.fst.fst), MidState.good x.fst.snd x.snd track) := by
    change Machine.closeEval (ProbOracleComp.sample _) = _
    erw [Machine.closeEval_sample, ProbComp.eval_bind, eval_runWithIdealPure, hHandle,
      ProbOracleComp.runWith_map, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    simp only [shouldEscape, updateTrack, Bool.false_eq_true, ↓reduceIte]
    exact ProbComp.eval_pure _
  erw [hev, PMF.mem_support_bind_iff] at hy
  obtain ⟨x, hx, hyEq⟩ := hy
  erw [PMF.mem_support_pure_iff] at hyEq
  rw [hyEq]; exact hPres x hx

/-- `midInv` is preserved under all non-outer queries (honest party inputs, corrupt party inputs,
and all three subroutine channels `fHComAnd`, `dynFotFwd`, `dynFotRev`). -/
theorem midInv_step_nonOuter (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × ComOTInput) ⊕ RoutedNetQ 2 ComOTInput ComOTFullNetQ)
    (hNonOuter : ∀ nq, q ≠ .inr (.inr (.outer nq)))
    (s : (comOTMidMachine cap otCap κ C).State) (hs : midInv cap otCap κ C s)
    (y : execSpec 2 ComOTInput ComOTOutput
        (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR) q ×
      (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle q).run s)).support) :
    midInv cap otCap κ C y.2 := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨j, sq⟩))
  · exact midInv_step_inl cap otCap κ C i x s hs y hy
  · exact midInv_step_inr_inl cap otCap κ C i x s hs y hy
  · exact absurd rfl (hNonOuter nq)
  · fin_cases j
    · exact midInv_step_sub_hcom cap otCap κ C sq s hs y hy
    · cases s with
      | escaped real =>
        exact midInv_escaped_step cap otCap κ C (.inr (.inr (.sub ⟨1, by decide⟩ sq))) real y hy
      | good sim ideal track =>
        exact midInv_step_sub_aux cap otCap κ C ⟨1, by decide⟩ sq
          (simHandleFotSub C (otCap κ) κ 0 sq sim) (fun r => .inr ⟨1, r⟩) sim ideal track rfl
          (runWith_simHandleFotSub hs 0 sq) y hy
    · cases s with
      | escaped real =>
        exact midInv_escaped_step cap otCap κ C (.inr (.inr (.sub ⟨2, by decide⟩ sq))) real y hy
      | good sim ideal track =>
        exact midInv_step_sub_aux cap otCap κ C ⟨2, by decide⟩ sq
          (simHandleFotSub C (otCap κ) κ 1 sq sim) (fun r => .inr ⟨2, r⟩) sim ideal track rfl
          (runWith_simHandleFotSub hs 1 sq) y hy

end Cslib.Crypto.Protocols.UC
