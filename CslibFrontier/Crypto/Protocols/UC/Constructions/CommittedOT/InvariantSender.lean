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
import all CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
import all CslibFrontier.Crypto.Protocols.UC.Functionality.CommittedOT
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MajorityCircuit
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Layout
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantFrame
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantParty
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSenderBase
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Mid-Machine Invariant Preservation: Honest-Sender Outer Steps

Proves `midInv` preservation for the remaining honest-sender outer network queries
(`senderStep` across all phases `rotSend`..`waitFinal` and `deliverD`), combining them with
`midInv_step_deliverCoinR` from `InvariantSenderBase` into `midInv_step_senderStep` and
`midInv_step_deliverD`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

private theorem rotIdx_div2 (κ j k : ℕ) (s : Bool) : rotIdx κ j k s / 2 = pairIdx κ j k := by
  unfold rotIdx
  cases s with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    omega

private theorem pairIdx_div_mod (κ idx : ℕ) :
    pairIdx κ (idx / privRep κ) (idx % privRep κ) = idx :=
  pairIdx_decodePair κ idx

private theorem rotIdx_eq_decodePair {κ j' k' idx : ℕ} {side' s : Bool}
    (h : rotIdx κ j' k' side' = rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 s) :
    pairIdx κ j' k' = idx ∧ side' = s := by
  refine ⟨?_, ?_⟩
  · have hd := congrArg (· / 2) h
    simpa [rotIdx_div2, pairIdx_div_mod] using hd
  · have hm := congrArg (· % 2) h
    cases side' <;> cases s <;> simp [rotIdx] at hm ⊢

private theorem cSSlot_ne_aSlot_any {c κ otId j1 k1 j2 k2 : ℕ} {side b : Bool}
    (hj2 : j2 < majWidth κ) (hk2 : k2 < privRep κ) :
    cSSlot c κ otId j1 k1 ≠ aSlot c κ otId j2 k2 side b := by
  have hr : rotIdx κ j2 k2 side < 2 * numPairs κ := by simpa [numRots] using rotIdx_lt hj2 hk2 side
  cases b <;> unfold cSSlot aSlot a0Slot a1Slot <;> simp <;> omega

private theorem aSlot_in_senderWindow {c κ otId j k : ℕ} (hj : j < majWidth κ) (hk : k < privRep κ)
    (side b : Bool) :
    otBase c κ otId ≤ aSlot c κ otId j k side b ∧
      aSlot c κ otId j k side b < otBase c κ otId + 5 * numPairs κ := by
  have hr : rotIdx κ j k side < 2 * numPairs κ := by simpa [numRots] using rotIdx_lt hj hk side
  cases b <;> unfold aSlot a0Slot a1Slot <;> simp <;> omega

private theorem cSSlot_ne_of_pairIdx_ne {c κ otId p1 p2 : ℕ} (h1 : p1 < numPairs κ)
    (h2 : p2 < numPairs κ) (hne : p1 ≠ p2) :
    cSSlot c κ otId (p1 / privRep κ) (p1 % privRep κ) ≠
      cSSlot c κ otId (p2 / privRep κ) (p2 % privRep κ) := fun h => hne (by
  have hd1 := decodePair_lt h1
  have hd2 := decodePair_lt h2
  have hi := cSSlot_inj hd1.1 hd1.2 hd2.1 hd2.2 h
  have hpe := congrArg (fun q : ℕ × ℕ => pairIdx κ q.1 q.2) (Prod.ext hi.2.1 hi.2.2)
  simpa [pairIdx_div_mod] using hpe)

private theorem aSlot_ne_of_pairIdx_ne {c κ otId p1 p2 : ℕ} {s1 s2 b1 b2 : Bool}
    (h1 : p1 < numPairs κ) (h2 : p2 < numPairs κ) (hne : p1 ≠ p2) :
    aSlot c κ otId (p1 / privRep κ) (p1 % privRep κ) s1 b1 ≠
      aSlot c κ otId (p2 / privRep κ) (p2 % privRep κ) s2 b2 := fun h => hne (by
  have hd1 := decodePair_lt h1
  have hd2 := decodePair_lt h2
  have hi := aSlot_inj hd1.1 hd1.2 hd2.1 hd2.2 h
  have hpe := congrArg (fun q : ℕ × ℕ => pairIdx κ q.1 q.2) (Prod.ext hi.2.1 hi.2.2.1)
  simpa [pairIdx_div_mod] using hpe)

private theorem cSSlot_in_senderWindow {c κ otId j k : ℕ} (hj : j < majWidth κ)
    (hk : k < privRep κ) :
    otBase c κ otId ≤ cSSlot c κ otId j k ∧
      cSSlot c κ otId j k < otBase c κ otId + 5 * numPairs κ := by
  have hp := pairIdx_lt hj hk
  unfold cSSlot
  omega

private theorem alignList_length_ne_one {c κ otId j : ℕ} {surv delta : ℕ → ℕ → Bool} {br : Bool} :
    (alignList c κ otId surv delta br j).length ≠ 1 := by
  rw [alignList_length]
  have := privRep_pos κ
  omega

private theorem eOpenList_length_ne_one {c κ otId sl : ℕ} {surv0 delta0 : ℕ → Bool} {br : Bool} :
    (eOpenList c κ otId surv0 delta0 br sl).length ≠ 1 := by
  rw [eOpenList_length]
  have := privRep_pos κ
  omega

private theorem alignList_ne_eOpenList {c κ otId j sl : ℕ} {surv delta : ℕ → ℕ → Bool}
    {surv0 delta0 : ℕ → Bool} {bA bE : Bool} :
    alignList c κ otId surv delta bA j ≠ eOpenList c κ otId surv0 delta0 bE sl := fun h => by
  have hlen := congrArg List.length h
  rw [alignList_length, eOpenList_length] at hlen
  have : 4 ≤ privRep κ := by
    unfold privRep
    omega
  omega

private theorem eq_some_of_isSome_getD {o : Option Bool} {b : Bool} (hS : o.isSome = true)
    (hG : o.getD false = b) : o = some b := by
  obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.mp hS
  simpa using hG

/-- Preservation bundle for updating a sender bank's `opened` table at non-user sender lists. -/
private def SenderOpenMeta (c κ otId : ℕ) (op0 op : List ℕ → Option Bool) : Prop :=
  (∀ l, l.all (· < c) = true → op l = op0 l) ∧
  (∀ l, (op0 l).isSome = true → (op l).isSome = true) ∧
  (∀ ot' ≠ otId, ∀ ids, isSenderList c κ ot' ids → op ids = op0 ids) ∧
  (∀ ot', ∀ ids, isRecvList c κ ot' ids → op ids = op0 ids)

private theorem SenderOpenMeta.refl (c κ otId : ℕ) (op0 : List ℕ → Option Bool) :
    SenderOpenMeta c κ otId op0 op0 :=
  ⟨fun _ _ => rfl, fun _ h => h, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Inductive extension of `SenderOpenMeta` by one non-user sender list `l0` (`coinOpen`,
`openAlign`, `deliverD`). -/
private theorem SenderOpenMeta.step {c κ otId : ℕ} {op0 op : List ℕ → Option Bool}
    (hm : SenderOpenMeta c κ otId op0 op) {l0 : List ℕ} {v : Bool} (hGe : ∃ x ∈ l0, c ≤ x)
    (hRng : ∀ x ∈ l0, x < c ∨ (otBase c κ otId ≤ x ∧ x < otBase c κ otId + 5 * numPairs κ)) :
    SenderOpenMeta c κ otId op0 (Function.update op l0 (some v)) :=
  ⟨fun l hl => (Function.update_of_ne (fun hEq => by
       obtain ⟨x, hx, hge⟩ := hGe
       have hlt : x < c := by simpa using List.all_eq_true.mp hl x (hEq ▸ hx)
       omega) _ _).trans (hm.1 l hl),
   fun l hl => by
     by_cases h1 : l = l0
     · simp [h1]
     · exact (Function.update_of_ne h1 _ _).symm ▸ hm.2.1 l hl,
   fun ot' hne ids hSnd =>
     (Function.update_of_ne (isSenderList_ne_of_range hRng hSnd hne.symm) _ _).trans
       (hm.2.2.1 ot' hne ids hSnd),
   fun ot' ids hRec =>
     (Function.update_of_ne (isRecvList_ne_of_senderRange hRng hRec) _ _).trans
       (hm.2.2.2 ot' ids hRec)⟩

private theorem SenderOpenMeta.step_single {c κ otId x : ℕ} {op0 op : List ℕ → Option Bool}
    (hm : SenderOpenMeta c κ otId op0 op) {v : Bool}
    (hx : otBase c κ otId ≤ x ∧ x < otBase c κ otId + 5 * numPairs κ) :
    SenderOpenMeta c κ otId op0 (Function.update op [x] (some v)) :=
  hm.step ⟨x, List.mem_singleton_self _, by unfold otBase at hx; omega⟩
    fun _ hy => Or.inr (List.mem_singleton.mp hy ▸ hx)

/-! ### Support characterization of `ensureABit` -/

private theorem runWith_ensureABit {C : Finset (Fin 2)} {sender : Fin 2} {otId rIdx : ℕ}
    {which : Bool} {s s' : ComOTSimState} {ideal ideal' : ComOTState} {v : Bool}
    (h : ((v, s'), ideal') ∈
      (ProbOracleComp.runWith (idealPureOracle C)
        (ensureABit sender otId rIdx which s) ideal).support) :
    ideal' = ideal ∧ s'.simHCom = s.simHCom ∧ s'.simFOT = s.simFOT ∧
      s'.simSender = s.simSender ∧ s'.simRecv = s.simRecv ∧
      s'.simSenderAnn = s.simSenderAnn ∧ s'.simRecvAnn = s.simRecvAnn ∧
      s'.simSentCoinR = s.simSentCoinR ∧ s'.simABits sender otId rIdx which = some v ∧
      (∀ s1 ot1 r1 b1, (s1 ≠ sender ∨ ot1 ≠ otId ∨ r1 ≠ rIdx ∨ b1 ≠ which) →
        s'.simABits s1 ot1 r1 b1 = s.simABits s1 ot1 r1 b1) ∧
      (∀ s1 ot1 r1 b1, (s.simABits s1 ot1 r1 b1).isSome = true →
        s'.simABits s1 ot1 r1 b1 = s.simABits s1 ot1 r1 b1) := by
  unfold ensureABit at h
  cases hcur : s.simABits sender otId rIdx which with
  | some w =>
    simp only [hcur, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcur, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | none =>
    simp only [hcur] at h
    rw [ProbOracleComp.runWith_sample_bind] at h
    simp only [ProbOracleComp.runWith_pure] at h
    supp_cases h with ⟨b, _, ⟨hEq, rfl⟩, rfl⟩
    subst b
    have hNe : ∀ s1 ot1 r1 b1, (s1 ≠ sender ∨ ot1 ≠ otId ∨ r1 ≠ rIdx ∨ b1 ≠ which) →
        (s.setABit sender otId rIdx which v).simABits s1 ot1 r1 b1 = s.simABits s1 ot1 r1 b1 :=
      fun s1 ot1 r1 b1 hne => setABit_ne s sender s1 otId ot1 rIdx r1 which b1 v hne
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [ComOTSimState.setABit], hNe, ?_⟩
    intro s1 ot1 r1 b1 hSome
    by_cases hEq : s1 = sender ∧ ot1 = otId ∧ r1 = rIdx ∧ b1 = which
    · rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      simp [hcur] at hSome
    · exact hNe s1 ot1 r1 b1 (by tauto)

/-! ### Shared honest-sender `RecvSlotInv`, `FotRel`, and `goodInv_sender_openStep` frames -/

/-- Reused `RecvSlotInv` preservation across late honest-sender steps (`coinOpen`, `auditVerify`,
`waitDelta`, `openAlign`, `verifyZ`, `verifyCirc`, `deliverD`). -/
private theorem RecvSlotInv.of_sender_open {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    (hR0 : RecvSlotInv C c oc κ sender otId sim ideal track) (hs : sender ∉ C)
    {tr' : SlotTrack} {op' : List ℕ → Option Bool}
    (hAux : sim'.simRecv = sim.simRecv ∧ sim'.simRecvAnn = sim.simRecvAnn ∧
      sim'.simSentCoinR = sim.simSentCoinR ∧ sim'.simFOT = sim.simFOT)
    (hBankSelf : sim'.simHCom.hcom.bank sender =
      { sim.simHCom.hcom.bank sender with opened := op' })
    (hBankR : sim'.simHCom.hcom.bank (1 - sender) = sim.simHCom.hcom.bank (1 - sender))
    (hId : ideal'.hcomAnd = ideal.hcomAnd ∧ ideal'.otSlots sender otId = ideal.otSlots sender otId)
    (hTr : tr'.rCoinSent = (track sender otId).rCoinSent ∧
      tr'.rAudited = (track sender otId).rAudited ∧
      tr'.rOpenedDelta = (track sender otId).rOpenedDelta ∧
      tr'.rOpenedD = (track sender otId).rOpenedD ∧
      tr'.rAudSide = (track sender otId).rAudSide ∧ tr'.rAudB = (track sender otId).rAudB ∧
      tr'.rDelta = (track sender otId).rDelta ∧ tr'.rAlign0 = (track sender otId).rAlign0 ∧
      tr'.rAlign1 = (track sender otId).rAlign1 ∧ tr'.rDBit = (track sender otId).rDBit ∧
      (track sender otId).sOpenedCoin ≤ tr'.sOpenedCoin ∧
      (∀ p < (track sender otId).sOpenedCoin,
        tr'.sCS p = (track sender otId).sCS p ∧ tr'.sCR p = (track sender otId).sCR p) ∧
      (tr'.sOpenedE = false → (track sender otId).sOpenedE = false) ∧
      (5 ≤ (sim.simSender sender otId).stage ∧ (sim.simSender sender otId).data?.isSome = true) ∧
      (∀ surv delta br j, 1 ≤ j → j < majWidth κ →
        ∀ v, (sim.simHCom.hcom.bank sender).opened (alignList c κ otId surv delta br j) = some v →
        op' (alignList c κ otId surv delta br j) = some v)) :
    RecvSlotInv C c oc κ sender otId sim' ideal' (track.set sender otId tr') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ⟨hSt5, hDatS⟩, hAlOp⟩ := hTr
  have hTrSelf : (track.set sender otId tr') sender otId = tr' := by simp [MidTrack.set]
  exact
    { annMatch := fun sub h => by
        simpa only [hId.2, hId.1] using hR0.annMatch sub (by simpa only [hAux.2.1] using h)
      idealSubValid := fun sub h => by
        simpa only [hId.1] using hR0.idealSubValid sub (by simpa only [hId.2] using h)
      idleIff := by simpa only [hAux.1, hAux.2.1] using hR0.idleIff
      dataSub := fun d h => by
        simpa only [hId.2] using hR0.dataSub d (by simpa only [hAux.1] using h)
      doneIff := fun a b sl => by simpa only [hAux.1, hId.2] using hR0.doneIff a b sl
      doneHasOut := fun a b sl h => by
        simpa only [hId.2] using hR0.doneHasOut a b sl (by simpa only [hAux.1] using h)
      delHasSub := by simpa only [hId.2] using hR0.delHasSub
      abortedIff := by simpa only [hAux.1, hId.2] using hR0.abortedIff
      notBothDoneAborted := by simpa only [hId.2] using hR0.notBothDoneAborted
      idxBounds := by simpa only [hAux.1] using hR0.idxBounds
      rCoinSentEq := by simpa only [hAux.1, hTrSelf, h1] using hR0.rCoinSentEq
      rAuditedEq := fun hNC => by simpa only [hAux.1, hTrSelf, h2] using hR0.rAuditedEq hNC
      rOpenedDeltaEq := by simpa only [hAux.1, hTrSelf, h3] using hR0.rOpenedDeltaEq
      rOpenedDEq := by simpa only [hAux.1, hTrSelf, h4] using hR0.rOpenedDEq
      rAlignZero := by simpa only [hTrSelf, h8, h9] using hR0.rAlignZero
      sentCoinRDom := fun p => by simpa only [hAux.2.2.1, hTrSelf, h1] using hR0.sentCoinRDom p
      trackDataMatch := fun d hd => by
        rw [hAux.1] at hd ⊢
        dsimp only
        rw [hTrSelf]
        obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := hR0.trackDataMatch d hd
        refine ⟨by simpa [h1, hAux.2.2.1] using t1, by simpa [h1, h5, h6, hBankSelf] using t2,
          by simpa [h5] using t3, by simpa [h3, h7] using t4, h8.symm ▸ t5, h9.symm ▸ t6,
          fun j hj1 hj2 => ?_, by simpa [h10] using t8⟩
        have hjLt : j < majWidth κ := by
          have hBd := hR0.idxBounds
          cases h0 : sim.simRecv sender otId <;> simp only [h0] at hj2 hBd <;> omega
        obtain ⟨ha0, ha1⟩ := t7 j hj1 hj2
        rw [hBankSelf, h8, h9]
        exact ⟨hAlOp _ _ false j hj1 hjLt _ ha0, hAlOp _ _ true j hj1 hjLt _ ha1⟩
      noEscapeSend := fun hC => absurd hC hs
      afterRotRecv := fun j hj k hk side h => by
        simpa only [hBankSelf, hAux.2.2.2] using
          hR0.afterRotRecv j hj k hk side (by simpa only [hAux.1, hTrSelf, h1] using h)
      recvScratchHasSender := by
        simpa only [hBankR, hAux.2.2.2] using hR0.recvScratchHasSender
      afterWaitCoinS := fun hC => absurd hC hs
      corruptSendCoinTrack := fun hC => absurd hC hs
      sFailedAnyWitness := fun hC => absurd hC hs
      corruptSendAudPassed := fun hC => absurd hC hs
      corruptSendNoFailAfterAudit := fun hC => absurd hC hs
      corruptSenderNoEarlySub := fun hC => absurd hC hs
      honestPairSync := fun _ dR hdR pIdx hpIdx => by
        rw [hAux.1] at hdR hpIdx
        rw [hTrSelf]
        obtain ⟨p1, p2, p3⟩ := hR0.honestPairSync hs dR hdR pIdx hpIdx
        obtain ⟨dS0, hdS0⟩ := Option.isSome_iff_exists.mp hDatS
        exact ⟨lt_of_lt_of_le p1 h11, (h12 pIdx p1).1.symm ▸ p2,
          fun _ _ _ => (h12 pIdx p1).2.symm ▸ p3 dS0 hdS0 hSt5⟩
      rDeltaOpened := fun p hp => by
        dsimp only
        rw [hTrSelf, h5, h7, hBankR]
        exact hR0.rDeltaOpened p (by simpa only [hTrSelf, h3] using hp)
      rDeltaOpenDom := fun j hj k hk side v hv => by
        dsimp only
        rw [hTrSelf, h3, h5, h7]
        exact hR0.rDeltaOpenDom j hj k hk side v (by simpa only [hBankR] using hv)
      rDBitOpened := fun hD d hd => by
        rw [hTrSelf, h10, hBankR]
        exact hR0.rDBitOpened (by simpa only [hTrSelf, h4] using hD)
          d (by simpa only [hAux.1] using hd)
      rDOpenDom := fun sc hsc v hv => by
        rw [hTrSelf, h4, h10]
        exact hR0.rDOpenDom sc hsc v (by simpa only [hBankR] using hv)
      noEarlyFinalOpen := fun sOut sC e0 e1 hlt hSt => by
        rw [hBankR]
        rw [hAux.1, hTrSelf] at hSt
        exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (hSt.imp id fun ⟨_, hE⟩ => ⟨hs, h13 hE⟩) }

/-- Specialization of `RecvSlotInv.of_sender_open` for pure phase transitions (`auditVerify`,
`waitDelta`, `verifyZ`, `verifyCirc`). -/
private theorem RecvSlotInv.of_sender_latePhase {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hR0 : RecvSlotInv C c oc κ sender otId sim ideal track) (hs : sender ∉ C)
    {next : SimSenderPhase} {tr' : SlotTrack}
    (hOld5 : 5 ≤ (sim.simSender sender otId).stage ∧
      (sim.simSender sender otId).data?.isSome = true)
    (hTr : tr'.rCoinSent = (track sender otId).rCoinSent ∧
      tr'.rAudited = (track sender otId).rAudited ∧
      tr'.rOpenedDelta = (track sender otId).rOpenedDelta ∧
      tr'.rOpenedD = (track sender otId).rOpenedD ∧
      tr'.rAudSide = (track sender otId).rAudSide ∧ tr'.rAudB = (track sender otId).rAudB ∧
      tr'.rDelta = (track sender otId).rDelta ∧ tr'.rAlign0 = (track sender otId).rAlign0 ∧
      tr'.rAlign1 = (track sender otId).rAlign1 ∧ tr'.rDBit = (track sender otId).rDBit ∧
      tr'.sOpenedCoin = (track sender otId).sOpenedCoin ∧
      tr'.sCS = (track sender otId).sCS ∧ tr'.sCR = (track sender otId).sCR ∧
      tr'.sOpenedE = (track sender otId).sOpenedE) :
    RecvSlotInv C c oc κ sender otId (sim.setSender sender otId next) ideal
      (track.set sender otId tr') :=
  hR0.of_sender_open hs ⟨rfl, rfl, rfl, rfl⟩ rfl rfl ⟨rfl, rfl⟩
    ⟨hTr.1, hTr.2.1, hTr.2.2.1, hTr.2.2.2.1, hTr.2.2.2.2.1, hTr.2.2.2.2.2.1, hTr.2.2.2.2.2.2.1,
     hTr.2.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.2.2.1,
     hTr.2.2.2.2.2.2.2.2.2.2.1.ge,
     fun p _ => ⟨congrFun hTr.2.2.2.2.2.2.2.2.2.2.2.1 p, congrFun hTr.2.2.2.2.2.2.2.2.2.2.2.2.1 p⟩,
     fun h => hTr.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h, hOld5, fun _ _ _ _ _ _ _ h => h⟩

/-- Shared `FotRel` preservation for late honest-sender steps (`coinOpen`, `openAlign`, `deliverD`,
`waitFinal`) where `simFOT`, `simRecv`, and `senderRotLim = numRots κ` are unchanged. -/
private theorem FotRel.of_sender_open {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {next : SimSenderPhase} {sim sim' : ComOTSimState} {track : MidTrack}
    {tr' : SlotTrack} (hf : FotRel C c oc κ sim track) (hs : sender ∉ C)
    (hOldRot : senderRotLim κ (sim.simSender sender otId) = numRots κ)
    (hOldNotAb : sim.simSender sender otId ≠ .aborted)
    (hPhSelf : sim'.simSender sender otId = next) (hNewRot : senderRotLim κ next = numRots κ)
    (hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simSender s1 ot1 = sim.simSender s1 ot1)
    (hAux : sim'.simFOT = sim.simFOT ∧ sim'.simRecv = sim.simRecv)
    (hABExt : ∀ s1 ot1 r1 b1, (sim.simABits s1 ot1 r1 b1).isSome = true →
      sim'.simABits s1 ot1 r1 b1 = sim.simABits s1 ot1 r1 b1)
    (hKnown : ∀ d' (_ : d' ∉ C) ot' (_ : ot' < oc) j' (_ : j' < majWidth κ) k' (_ : k' < privRep κ)
      side' β, (sim'.simABits d' ot' (rotIdx κ j' k' side') β).isSome = true →
      let sid : ComOTSid := ⟨ot', j', k', side'⟩
      ((1 - d') ∈ C ∧ ((sim'.simFOT d' sid).getD {}).senderMsgs.isSome = true ∧
        ((sim'.simFOT d' sid).getD {}).receiverChoice = some β) ∨
      (pairIdx κ j' k' < (track.set sender otId tr' d' ot').sOpenedCoin ∧
        let pIdx := pairIdx κ j' k'
        let aud := (track.set sender otId tr' d' ot').sCS pIdx ^^
          (track.set sender otId tr' d' ot').sCR pIdx
        side' = aud ∨ ((1 - d') ∈ C ∧ side' = !aud ∧
          β = ((sim'.simHCom.hcom.bank (1 - d')).bits (bSlot c κ ot' j' k' side')).getD false))) :
    FotRel C c oc κ sim' (track.set sender otId tr') :=
  { hf with
    delNotAborted := fun d' sid' h => by
      simpa only [hAux.1] using hf.delNotAborted d' sid' (by simpa only [hAux.1] using h)
    delHasBoth := fun d' sid' h => by
      simpa only [hAux.1] using hf.delHasBoth d' sid' (by simpa only [hAux.1] using h)
    honestSenderInRange := fun d' hd' sid' h1 h2 h3 hab => by
      rw [hAux.1]
      by_cases hEq : d' = sender ∧ sid'.otId = otId
      · rcases hEq with ⟨rfl, h2'⟩
        rw [h2', hPhSelf, hNewRot]
        have hOld := hf.honestSenderInRange d' hd' sid' h1 h2 h3 (by simpa [h2'] using hOldNotAb)
        rwa [h2', hOldRot] at hOld
      · rw [hPhNe _ _ (not_and_or.mp hEq)] at hab ⊢
        exact hf.honestSenderInRange d' hd' sid' h1 h2 h3 hab
    honestSenderOutOfRange := fun d' hd' sid' h => by
      simpa only [hAux.1] using hf.honestSenderOutOfRange d' hd' sid' h
    honestRecvInRange := fun d' hd' sid' h1 h2 h3 hab => by
      simpa only [hAux.1, hAux.2] using
        hf.honestRecvInRange d' hd' sid' h1 h2 h3 (by simpa only [hAux.2] using hab)
    honestRecvOutOfRange := fun d' hd' sid' h => by
      simpa only [hAux.1] using hf.honestRecvOutOfRange d' hd' sid' h
    corruptRecvDeliveredABit := fun d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC => by
      rw [hAux.1] at hDel hSM hRC
      have hOld := hf.corruptRecvDeliveredABit d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC
      rw [hABExt _ _ _ _ (by simp [hOld])]
      exact hOld
    simABitsKnown := hKnown }

/-- Specialization of `FotRel.of_sender_open` when `simABits`, `sOpenedCoin`, `sCS`, `sCR` are
unchanged (`openAlign`, `deliverD`, `waitFinal`). -/
private theorem FotRel.of_sender_lateOpen {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {next : SimSenderPhase} {sim sim' : ComOTSimState} {track : MidTrack}
    {tr' : SlotTrack} (hf : FotRel C c oc κ sim track) (hs : sender ∉ C)
    (hOldRot : senderRotLim κ (sim.simSender sender otId) = numRots κ)
    (hOldNotAb : sim.simSender sender otId ≠ .aborted)
    (hPhSelf : sim'.simSender sender otId = next) (hNewRot : senderRotLim κ next = numRots κ)
    (hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simSender s1 ot1 = sim.simSender s1 ot1)
    (hAux : sim'.simFOT = sim.simFOT ∧ sim'.simRecv = sim.simRecv ∧ sim'.simABits = sim.simABits)
    (hBankOther : ∀ q ≠ sender, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q)
    (hTr : tr'.sOpenedCoin = (track sender otId).sOpenedCoin ∧
      tr'.sCS = (track sender otId).sCS ∧ tr'.sCR = (track sender otId).sCR) :
    FotRel C c oc κ sim' (track.set sender otId tr') :=
  hf.of_sender_open hs hOldRot hOldNotAb hPhSelf hNewRot hPhNe ⟨hAux.1, hAux.2.1⟩
    (fun _ _ _ _ _ => by rw [hAux.2.2]) fun d1 hd1 ot1 hot1 j1 hj1 k1 hk1 s1' β hSome => by
      rw [hAux.2.2] at hSome
      have hTrEq : (track.set sender otId tr' d1 ot1).sOpenedCoin = (track d1 ot1).sOpenedCoin ∧
          (track.set sender otId tr' d1 ot1).sCS = (track d1 ot1).sCS ∧
          (track.set sender otId tr' d1 ot1).sCR = (track d1 ot1).sCR := by
        by_cases hEq : d1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          simpa [MidTrack.set] using hTr
        · rw [MidTrack.set_ne track sender d1 otId ot1 tr' (not_and_or.mp hEq)]
          exact ⟨rfl, rfl, rfl⟩
      rcases hf.simABitsKnown d1 hd1 ot1 hot1 j1 hj1 k1 hk1 s1' β hSome with h1 | ⟨h2, h3⟩
      · exact Or.inl (by simpa only [hAux.1] using h1)
      · rw [hTrEq.1, hTrEq.2.1, hTrEq.2.2]
        exact Or.inr ⟨h2, h3.imp id fun ⟨hC', hSide, hβ⟩ =>
          ⟨hC', hSide, by simpa only [hBankOther (1 - d1) (fun h => hs (h ▸ hC'))] using hβ⟩⟩

private theorem goodInv_sender_openStep {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {next : SimSenderPhase} {tr' : SlotTrack}
    {op' : List ℕ → Option Bool}
    (hOldNotAb : sim.simSender sender otId ≠ .aborted) (hNextNotAb : next ≠ .aborted)
    (hPhSelf : sim'.simSender sender otId = next)
    (hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simSender s1 ot1 = sim.simSender s1 ot1)
    (hRotLim : senderRotLim κ next = senderRotLim κ (sim.simSender sender otId))
    (hCSLim : senderCSLim κ next = senderCSLim κ (sim.simSender sender otId))
    (hAux : sim'.simRecv = sim.simRecv ∧ sim'.simSenderAnn = sim.simSenderAnn ∧
      sim'.simRecvAnn = sim.simRecvAnn ∧ sim'.simSentCoinR = sim.simSentCoinR ∧
      sim'.simFOT = sim.simFOT ∧ sim'.simHCom.andSlots = sim.simHCom.andSlots)
    (hBankSelf : sim'.simHCom.hcom.bank sender =
      { sim.simHCom.hcom.bank sender with opened := op' })
    (hBankOther : ∀ q ≠ sender, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q)
    (hOpMeta : SenderOpenMeta (cap κ) κ otId (sim.simHCom.hcom.bank sender).opened op')
    (hABNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simABits s1 ot1 = sim.simABits s1 ot1)
    (hId : ideal'.otCap = ideal.otCap ∧ ideal'.hcomAnd = ideal.hcomAnd ∧
      (∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → ideal'.otSlots s1 ot1 = ideal.otSlots s1 ot1) ∧
      ((1 - sender) ∉ C → ideal'.otSlots sender otId = ideal.otSlots sender otId))
    (hFot : FotRel C (cap κ) (otCap κ) κ sim' (track.set sender otId tr'))
    (hSNew : SenderSlotInv C (cap κ) (otCap κ) κ sender otId sim' ideal'
      (track.set sender otId tr'))
    (hRTrack : (1 - sender) ∉ C →
      tr'.rCoinSent = (track sender otId).rCoinSent ∧
      tr'.rAudited = (track sender otId).rAudited ∧
      tr'.rOpenedDelta = (track sender otId).rOpenedDelta ∧
      tr'.rOpenedD = (track sender otId).rOpenedD ∧
      tr'.rAudSide = (track sender otId).rAudSide ∧ tr'.rAudB = (track sender otId).rAudB ∧
      tr'.rDelta = (track sender otId).rDelta ∧ tr'.rAlign0 = (track sender otId).rAlign0 ∧
      tr'.rAlign1 = (track sender otId).rAlign1 ∧ tr'.rDBit = (track sender otId).rDBit ∧
      (track sender otId).sOpenedCoin ≤ tr'.sOpenedCoin ∧
      (∀ p < (track sender otId).sOpenedCoin,
        tr'.sCS p = (track sender otId).sCS p ∧ tr'.sCR p = (track sender otId).sCR p) ∧
      (tr'.sOpenedE = false → (track sender otId).sOpenedE = false) ∧
      (5 ≤ (sim.simSender sender otId).stage ∧ (sim.simSender sender otId).data?.isSome = true) ∧
      (∀ surv delta br j, 1 ≤ j → j < majWidth κ →
        ∀ v, (sim.simHCom.hcom.bank sender).opened (alignList (cap κ) κ otId surv delta br j) =
          some v →
        op' (alignList (cap κ) κ otId surv delta br j) = some v)) :
    GoodInv C cap otCap κ sim' ideal' (track.set sender otId tr') := by
  have hOccS : ∀ ot off,
      scratchOcc κ (sim'.simSender sender ot) (sim'.simRecv (1 - sender) ot) off =
      scratchOcc κ (sim.simSender sender ot) (sim.simRecv (1 - sender) ot) off := fun ot off => by
    rw [hAux.1]
    by_cases hotEq : ot = otId
    · subst hotEq
      rw [hPhSelf]
      unfold scratchOcc
      by_cases h4 : off < 4 * numPairs κ
      · simp only [h4, ↓reduceIte]
        cases h1 : next <;> cases h2 : sim.simSender sender ot <;>
          first | exact absurd h1 hNextNotAb | exact absurd h2 hOldNotAb |
            (simp only [h1, h2] at hRotLim; simp [hRotLim])
      · by_cases h5 : off < 5 * numPairs κ
        · simp only [h4, h5, ↓reduceIte]
          cases h1 : next <;> cases h2 : sim.simSender sender ot <;>
            first | exact absurd h1 hNextNotAb | exact absurd h2 hOldNotAb |
              (simp only [h1, h2] at hCSLim; simp [hCSLim])
        · simp only [h4, h5, ↓reduceIte]
    · rw [hPhNe sender ot (Or.inr hotEq)]
  have hBitsEq : ∀ q, (sim'.simHCom.hcom.bank q).bits = (sim.simHCom.hcom.bank q).bits := fun q =>
    if hqs : q = sender then by rw [hqs, hBankSelf] else by rw [hBankOther q hqs]
  have hOpR : ∀ q ot1 ids, isRecvList (cap κ) κ ot1 ids →
      (sim'.simHCom.hcom.bank q).opened ids = (sim.simHCom.hcom.bank q).opened ids :=
    fun q ot1 ids hRec =>
      if hqs : q = sender then by
        rw [hqs, hBankSelf]
        exact hOpMeta.2.2.2 ot1 ids hRec
      else by rw [hBankOther q hqs]
  have hOpS : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → ∀ ids, isSenderList (cap κ) κ ot1 ids →
      (sim'.simHCom.hcom.bank s1).opened ids = (sim.simHCom.hcom.bank s1).opened ids :=
    fun s1 ot1 hne ids hSnd =>
      if hqs : s1 = sender then by
        subst hqs
        rw [hBankSelf]
        exact hOpMeta.2.2.1 ot1 (hne.resolve_left (not_not.mpr rfl)) ids hSnd
      else by rw [hBankOther s1 hqs]
  refine
    { otCapEq := hId.1.trans hInv.otCapEq
      bankRel := fun q => by
        by_cases hqs : q = sender
        · subst hqs
          have hb1 := (hInv.bankRel q).of_open_scratch hs ⟨op', hBankSelf, hOpMeta.1, hOpMeta.2.1⟩
            (by rw [hAux.2.2.2.2.2]) hOccS
          exact hb1.congr rfl (by rw [hId.2.1]) rfl (by rw [hId.2.1]) rfl rfl
        · exact (hInv.bankRel q).congr (hBankOther q hqs) (by rw [hId.2.1])
            (by rw [hAux.2.2.2.2.2]) (by rw [hId.2.1])
            (funext fun ot => hPhNe q ot (Or.inl hqs)) (by rw [hAux.1])
      fotRel := hFot
      senderSlot := fun s1 hs1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact hSNew
        · exact (hInv.senderSlot s1 hs1 ot1 hot1).of_other_open
            (hPhNe s1 ot1 (not_and_or.mp hEq)) (by rw [hAux.2.1]) (by rw [hAux.2.2.2.1])
            (hABNe s1 ot1 (not_and_or.mp hEq)) (fun _ _ _ => by rw [hAux.2.2.2.2.1])
            (hId.2.2.1 s1 ot1 (not_and_or.mp hEq))
            (MidTrack.set_ne track sender s1 otId ot1 tr' (not_and_or.mp hEq))
            (fun _ _ => by rw [hId.2.1]) (fun _ _ => by rw [hId.2.1])
            (fun _ _ => by rw [hBitsEq]) (hOpR (1 - s1) ot1) (hOpS s1 ot1 (not_and_or.mp hEq))
            (fun _ _ _ _ h => by simpa only [hAux.2.2.2.2.2] using h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs1 hC hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact (hInv.recvSlot s1 hr1 ot1 hot1).of_sender_open hs
            ⟨hAux.1, hAux.2.2.1, hAux.2.2.2.1, hAux.2.2.2.2.1⟩ hBankSelf
            (hBankOther (1 - s1) (show 1 - s1 ≠ s1 by omega)) ⟨hId.2.1, hId.2.2.2 hr1⟩
            (hRTrack hr1)
        · exact (hInv.recvSlot s1 hr1 ot1 hot1).of_other_open (by rw [hAux.1]) (by rw [hAux.2.2.1])
            (hPhNe s1 ot1 (not_and_or.mp hEq)) (by rw [hAux.2.2.2.1])
            (fun _ _ _ _ => by rw [hAux.2.2.2.2.1]) (hId.2.2.1 s1 ot1 (not_and_or.mp hEq))
            (MidTrack.set_ne track sender s1 otId ot1 tr' (not_and_or.mp hEq))
            (fun _ _ => by rw [hId.2.1]) (fun _ _ => by rw [hBitsEq])
            (hOpS s1 ot1 (not_and_or.mp hEq)) (hOpR (1 - s1) ot1)
            (fun _ _ _ h => by simpa only [hBitsEq] using h)
      corruptSenderIdle := fun s1 hC ot1 => by
        simpa only [hPhNe s1 ot1 (Or.inl fun h => hs (h ▸ hC)), hAux.2.1] using
          hInv.corruptSenderIdle s1 hC ot1
      corruptRecvIdle := fun s1 hC ot1 => by
        simpa only [hAux.1, hAux.2.2.1, hAux.2.2.2.1] using hInv.corruptRecvIdle s1 hC ot1
      outOfRangeIdle := fun s1 ot1 hge => by
        simpa only [hPhNe s1 ot1 (Or.inr (by omega)), hAux.1, hAux.2.1, hAux.2.2.1,
          hId.2.2.1 s1 ot1 (Or.inr (by omega)), hAux.2.2.2.1] using
          hInv.outOfRangeIdle s1 ot1 hge }

/-- Non-dependent condition helpers for `SenderSlotInv.of_step` and `of_mid_step`. -/
private def senderDeltaCond (κ pIdx : ℕ) : SimSenderPhase → Prop
  | .waitDelta _ idx => pIdx < idx
  | ph => 8 ≤ ph.stage ∧ pIdx < numPairs κ

private def senderAudCond (pIdx : ℕ) : SimSenderPhase → Prop
  | .auditVerify _ idx => pIdx < idx
  | ph => 7 ≤ ph.stage ∧ ph ≠ .aborted

private def senderCoinEq (κ : ℕ) (tr : SlotTrack) : SimSenderPhase → Prop
  | .idle | .rotSend _ _ | .waitRecvRot _ _ | .coinCommit _ _ | .waitCoinR _ _ => tr.sOpenedCoin = 0
  | .coinOpen _ idx => tr.sOpenedCoin = idx
  | .aborted => tr.sOpenedCoin ≤ numPairs κ
  | _ => tr.sOpenedCoin = numPairs κ

private def senderAlEq (κ : ℕ) (tr : SlotTrack) : SimSenderPhase → Prop
  | .idle | .rotSend _ _ | .waitRecvRot _ _ | .coinCommit _ _ | .waitCoinR _ _
  | .coinOpen _ _ | .auditVerify _ _ | .waitDelta _ _ => tr.sOpenedAlign = 1
  | .openAlign _ j => tr.sOpenedAlign = j
  | .aborted => 1 ≤ tr.sOpenedAlign ∧ tr.sOpenedAlign ≤ majWidth κ
  | _ => tr.sOpenedAlign = majWidth κ

private def senderEEq (tr : SlotTrack) : SimSenderPhase → Prop
  | .waitFinal _ _ _ _ | .done _ _ => tr.sOpenedE = true
  | .aborted => True
  | _ => tr.sOpenedE = false

/-- Shared `SenderSlotInv` boilerplate frame for stages 5..11 → 5..12 (`coinOpen`, `of_mid_step`,
`deliverD`). Discharges `annMatch`, `idealSubValid`, `idleIff`, `dataSub`, `doneIff`, `delHasSub`,
`abortedIff`, `notBothDoneAborted`, `afterWaitRecvRot`, and `honestCRSync`. -/
private theorem SenderSlotInv.of_step {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    (hS0 : SenderSlotInv C c oc κ sender otId sim ideal track)
    {d d' : SimSenderData} {next : SimSenderPhase} {tr' : SlotTrack}
    (hOldData : (sim.simSender sender otId).data? = some d)
    (hOldStage : 5 ≤ (sim.simSender sender otId).stage ∧ (sim.simSender sender otId).stage ≤ 11)
    (hPh' : sim'.simSender sender otId = next)
    (hNextData : next.data? = some d') (hNextStage : 5 ≤ next.stage ∧ next.stage ≤ 12)
    (hAux : sim'.simSenderAnn sender otId = sim.simSenderAnn sender otId ∧
      sim'.simSentCoinR sender otId = sim.simSentCoinR sender otId ∧
      sim'.simHCom.hcom.bank (1 - sender) = sim.simHCom.hcom.bank (1 - sender))
    (hId : ideal'.hcomAnd = ideal.hcomAnd ∧
      (ideal'.otSlots sender otId).senderSub = (ideal.otSlots sender otId).senderSub ∧
      (ideal'.otSlots sender otId).senderDelivered = (ideal.otSlots sender otId).senderDelivered ∧
      (ideal'.otSlots sender otId).senderAborted = (ideal.otSlots sender otId).senderAborted)
    (hSubEq : d'.slot0 = d.slot0 ∧ d'.slot1 = d.slot1 ∧ d'.slotOut = d.slotOut)
    (hTrCR : tr'.sCR = (track sender otId).sCR)
    (hIdx : senderIdxOk c κ next)
    (hCoinEq : senderCoinEq κ tr' next)
    (hAlEq : senderAlEq κ tr' next)
    (hEEq : senderEEq tr' next)
    (hAl0 : tr'.sAlign0 0 = false ∧ tr'.sAlign1 0 = false)
    (hTDM : (∀ pIdx < tr'.sOpenedCoin, d'.cSBits pIdx = tr'.sCS pIdx) ∧
      (∀ pIdx < numPairs κ, d'.cRBits pIdx = tr'.sCR pIdx) ∧
      (∀ pIdx, senderDeltaCond κ pIdx next →
        d'.deltaBits pIdx = tr'.sDelta pIdx ∧
        let (j, k) := decodePair κ pIdx
        (sim.simHCom.hcom.bank (1 - sender)).opened [bSlot c κ otId j k (trSurv κ tr' j k),
          uSlot c κ otId] = some (tr'.sDelta pIdx)) ∧
      d'.align0 0 = false ∧ d'.align1 0 = false ∧
      (∀ j, 1 ≤ j → j < tr'.sOpenedAlign →
        d'.align0 j = tr'.sAlign0 j ∧ d'.align1 j = tr'.sAlign1 j))
    (hWF : ∀ d1 slotC e0 e1, next = .waitFinal d1 slotC e0 e1 →
      let r := 1 - sender
      let rBank := sim'.simHCom.hcom.bank r
      tr'.sE0 = e0 ∧ tr'.sE1 = e1 ∧ rBank.opened (dOpenList c κ otId slotC) = some tr'.sDBit ∧
      (r ∈ C →
        (ideal'.otSlots sender otId).recvSub = some ⟨slotC, d1.slotOut⟩ ∧
        (ideal'.otSlots sender otId).recvDelivered = true ∧
        ∃ z, (ideal'.otSlots sender otId).outputBit = some z ∧
          (rBank.bits slotC).isSome = true ∧
          let cBit := (rBank.bits slotC).getD false
          (if cBit then e1 else e0) = (simBlockABranch c κ sender otId 0 d1 sim' ^^ z)) ∧
      (r ∉ C →
        (ideal'.otSlots sender otId).recvSub = some ⟨slotC, d1.slotOut⟩ ∧
        (rBank.opened (finalCheckList c κ otId d1.slotOut slotC e0 e1) = some e0 →
          (ideal'.otSlots sender otId).recvDelivered = true ∧
          ∃ z, (ideal'.otSlots sender otId).outputBit = some z ∧
            (ideal'.hcomAnd.hcom.bank r).bits d1.slotOut = some z)))
    (hNoEsc : (1 - sender) ∈ C → escapeRecv κ tr' = false)
    (hRFail : (1 - sender) ∈ C → tr'.rFailedAny = true →
      ∃ pIdx < tr'.sOpenedCoin,
        let (j, k) := decodePair κ pIdx
        let aud := tr'.sCS pIdx ^^ tr'.sCR pIdx
        let rBank := sim'.simHCom.hcom.bank (1 - sender)
        sim'.simABits sender otId (rotIdx κ j k aud)
          ((rBank.bits (bSlot c κ otId j k aud)).getD false) ≠
          some ((rBank.bits (ySlot c κ otId j k aud)).getD false))
    (hCorDel : (1 - sender) ∈ C → (1 < tr'.sOpenedAlign ∨ tr'.sOpenedE = true) →
      ∀ pIdx < numPairs κ,
        let (j, k) := decodePair κ pIdx
        (sim'.simHCom.hcom.bank (1 - sender)).opened
          [bSlot c κ otId j k (trSurv κ tr' j k), uSlot c κ otId] = some (tr'.sDelta pIdx))
    (hPivot : (1 - sender) ∈ C → ∀ j < majWidth κ, ∀ k, tr'.pivot j = some k →
      k < privRep κ ∧ pairIdx κ j k < tr'.sOpenedCoin ∧
      recvSideSafe sim' c κ sender otId j k (trSurv κ tr' j k) = true)
    (hCoinTrack : (1 - sender) ∈ C → ∀ pIdx < tr'.sOpenedCoin,
      let (j, k) := decodePair κ pIdx
      let aud := tr'.sCS pIdx ^^ tr'.sCR pIdx
      let surv := !aud
      let rBank := sim'.simHCom.hcom.bank (1 - sender)
      let bAud := (rBank.bits (bSlot c κ otId j k aud)).getD false
      let yAud := (rBank.bits (ySlot c κ otId j k aud)).getD false
      let bSurv := (rBank.bits (bSlot c κ otId j k surv)).getD false
      let ySurv := (rBank.bits (ySlot c κ otId j k surv)).getD false
      (sim'.simABits sender otId (rotIdx κ j k aud) false).isSome = true ∧
      (sim'.simABits sender otId (rotIdx κ j k aud) true).isSome = true ∧
      (sim'.simABits sender otId (rotIdx κ j k surv) bSurv).isSome = true ∧
      (tr'.rFailedAny = false → sim'.simABits sender otId (rotIdx κ j k aud) bAud = some yAud) ∧
      (tr'.rBadBlock j = false → sim'.simABits sender otId (rotIdx κ j k surv) bSurv = some ySurv))
    (hAudPass : (1 - sender) ∈ C → ∀ pIdx < numPairs κ, senderAudCond pIdx next →
      let (j, k) := decodePair κ pIdx
      let aud := tr'.sCS pIdx ^^ tr'.sCR pIdx
      let rBank := sim'.simHCom.hcom.bank (1 - sender)
      sim'.simABits sender otId (rotIdx κ j k aud)
        ((rBank.bits (bSlot c κ otId j k aud)).getD false) =
        some ((rBank.bits (ySlot c κ otId j k aud)).getD false))
    (hNoFail : (1 - sender) ∈ C → 7 ≤ next.stage → tr'.rFailedAny = false)
    (hVerZ : (1 - sender) ∈ C → ∀ j < senderVerZLim κ next,
      let rBank := sim'.simHCom.hcom.bank (1 - sender)
      (rBank.bits (zSlot c κ otId j)).isSome = true ∧
      rBank.opened (zCheckList c κ otId (survSide κ d'.cSBits d'.cRBits j) j
        (d'.align0 j) (d'.align1 j)) = some (d'.align0 j))
    (hCorAlign : (1 - sender) ∈ C → ∀ j, 1 ≤ j → j < tr'.sOpenedAlign →
      let uCom := ((sim'.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId)).getD false
      (if uCom then d'.align1 j else d'.align0 j) =
        (simBlockABranch c κ sender otId j d' sim' ^^ simBlockABranch c κ sender otId 0 d' sim'))
    (hVerCirc : (1 - sender) ∈ C → ∀ g (hg : g < (majCircuit κ).gates.length),
      g < senderVerCircLim κ next →
      let r := 1 - sender
      let gate := (majCircuit κ).gates[g]'hg
      ((sim'.simHCom.hcom.bank r).bits (majWireSlot c κ otId gate.dst)).isSome = true ∧
      match gate with
      | .xor dst srcs const => (sim'.simHCom.hcom.bank r).opened (circXorList c κ otId dst srcs) =
          some const
      | .and dst a b => sim'.simHCom.andSlots r (majWireSlot c κ otId dst) =
          .verified (majWireSlot c κ otId a) (majWireSlot c κ otId b))
    (hNoEarlySub : (1 - sender) ∈ C → next.stage ≤ 11 →
      (ideal'.otSlots sender otId).recvSub = none ∧
        (ideal'.otSlots sender otId).recvDelivered = false ∧
        (ideal'.otSlots sender otId).recvAborted = false)
    (hHonAud : (1 - sender) ∉ C → ∀ pIdx < tr'.sOpenedCoin,
      let (j, k) := decodePair κ pIdx
      let aud := tr'.sCS pIdx ^^ tr'.sCR pIdx
      let sBank := sim'.simHCom.hcom.bank sender
      sBank.opened [cSSlot c κ otId j k] = some (tr'.sCS pIdx) ∧
      (∃ a0, sim'.simABits sender otId (rotIdx κ j k aud) false = some a0 ∧
        sBank.opened [a0Slot c κ otId j k aud] = some a0) ∧
      (∃ a1, sim'.simABits sender otId (rotIdx κ j k aud) true = some a1 ∧
        sBank.opened [a1Slot c κ otId j k aud] = some a1))
    (hCSDom : ∀ pIdx < numPairs κ, ∀ v,
      (sim'.simHCom.hcom.bank sender).opened
        [cSSlot c κ otId (decodePair κ pIdx).1 (decodePair κ pIdx).2] = some v →
      pIdx < tr'.sOpenedCoin ∧ v = tr'.sCS pIdx)
    (hNoEarlyE : ∀ surv0 delta0 br sl, sl < c → next.stage ≤ 11 →
      (sim'.simHCom.hcom.bank sender).opened (eOpenList c κ otId surv0 delta0 br sl) = none)
    (hHonE : ∀ d1 slotC e0 e1, next = .waitFinal d1 slotC e0 e1 →
      let surv0 := survSide κ d1.cSBits d1.cRBits 0
      let delta0 := fun k => d1.deltaBits (pairIdx κ 0 k)
      (sim'.simHCom.hcom.bank sender).opened (eOpenList c κ otId surv0 delta0 tr'.sDBit d1.slot0) =
          some e0 ∧
        (sim'.simHCom.hcom.bank sender).opened
          (eOpenList c κ otId surv0 delta0 (!tr'.sDBit) d1.slot1) = some e1)
    (hHonAl : (1 - sender) ∉ C → ∀ surv delta br j, 1 ≤ j → j < majWidth κ → ∀ v,
      (sim'.simHCom.hcom.bank sender).opened (alignList c κ otId surv delta br j) = some v →
      j < tr'.sOpenedAlign ∧
      ∃ br0, (∀ k < privRep κ,
        surv 0 k = trSurv κ tr' 0 k ∧ surv j k = trSurv κ tr' j k ∧
        (delta 0 k ^^ br) = (tr'.sDelta (pairIdx κ 0 k) ^^ br0) ∧
        (delta j k ^^ br) = (tr'.sDelta (pairIdx κ j k) ^^ br0)) ∧
      v = (if br0 then tr'.sAlign1 j else tr'.sAlign0 j))
    (hHonEDom : (1 - sender) ∉ C → ∀ surv0 delta0 br sl, sl < c → ∀ v,
      (sim'.simHCom.hcom.bank sender).opened (eOpenList c κ otId surv0 delta0 br sl) = some v →
      tr'.sOpenedE = true ∧
      ∃ br0 sSub, (ideal'.otSlots sender otId).senderSub = some sSub ∧
        (∀ k < privRep κ, surv0 k = trSurv κ tr' 0 k ∧
          (delta0 k ^^ br) = (tr'.sDelta (pairIdx κ 0 k) ^^ br0)) ∧
        ((br0 = tr'.sDBit ∧ sl = sSub.slot0 ∧ v = tr'.sE0) ∨
         (br0 = !tr'.sDBit ∧ sl = sSub.slot1 ∧ v = tr'.sE1))) :
    SenderSlotInv C c oc κ sender otId sim' ideal' (track.set sender otId tr') := by
  have hOldNe : sim.simSender sender otId ≠ .idle ∧ sim.simSender sender otId ≠ .aborted ∧
      (∀ sc sl, sim.simSender sender otId ≠ .done sc sl) ∧
      (∀ (_ : (1 - sender) ∈ C) (j : ℕ) (_ : j < majWidth κ) (k : ℕ) (_ : k < privRep κ)
        (side : Bool),
        ((sim.simHCom.hcom.bank (1 - sender)).bits (bSlot c κ otId j k side)).isSome = true ∧
        ((sim.simHCom.hcom.bank (1 - sender)).bits (ySlot c κ otId j k side)).isSome = true) ∧
      (∀ (_ : (1 - sender) ∉ C) (p : ℕ) (_ : p < numPairs κ),
        sim.simSentCoinR sender otId p = some ((track sender otId).sCR p)) := by
    cases h0 : sim.simSender sender otId <;>
      simp only [h0, SimSenderPhase.stage] at hOldStage ⊢ <;>
      first | omega | exact ⟨by simp, by simp, fun _ _ => by simp,
        fun hC j hj k hk side => hS0.afterWaitRecvRot hC j hj k hk side
          (Or.inl (by simp [h0, SimSenderPhase.stage])),
        fun hNC p hp => hS0.honestCRSync hNC p hp (by simp [h0, SimSenderPhase.stage])⟩
  have hNextNe : next ≠ .idle ∧ next ≠ .aborted ∧ ∀ sc sl, next ≠ .done sc sl := by
    cases next <;> simp only [SimSenderPhase.stage] at hNextStage ⊢ <;>
      first | omega | exact ⟨by simp, by simp, fun _ _ => by simp⟩
  have hDelF := hS0.notDelivered_of_ne_done hOldNe.2.2.1
  have hTrSelf : (track.set sender otId tr') sender otId = tr' := by simp [MidTrack.set]
  exact
    { annMatch := fun sub h => by
        simpa only [hId.2.1, hId.1] using hS0.annMatch sub (by simpa only [hAux.1] using h)
      idealSubValid := fun sub h => by
        simpa only [hId.1] using hS0.idealSubValid sub (by simpa only [hId.2.1] using h)
      idleIff := by
        rw [hPh', hAux.1]
        simp [hNextNe.1, hS0.annSome_of_ne_idle hOldNe.1]
      dataSub := fun d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1
        subst hd1
        have hSub := hS0.dataSub d hOldData
        simpa only [hId.2.1, hSubEq.1, hSubEq.2.1, hSubEq.2.2] using hSub
      doneIff := fun sc sl => by
        rw [hPh']
        simp [hNextNe.2.2 sc sl, hId.2.2.1, hDelF]
      delHasSub := fun h => by
        rw [hId.2.2.1, hDelF] at h
        cases h
      abortedIff := by
        rw [hPh']
        simp [hNextNe.2.1, hId.2.2.2, hS0.notAborted_of_ne_aborted hOldNe.2.1]
      notBothDoneAborted := fun h => by
        rw [hId.2.2.1, hDelF] at h
        cases h
      idxBounds := by
        rw [hPh']
        cases next <;> exact hIdx
      sOpenedCoinEq := by
        rw [hPh', hTrSelf]
        cases next <;> exact hCoinEq
      sOpenedAlignEq := by
        rw [hPh', hTrSelf]
        cases next <;> exact hAlEq
      sOpenedEEq := by
        rw [hPh', hTrSelf]
        cases next <;> exact hEEq
      sAlignZero := by simpa only [hTrSelf] using hAl0
      trackDataMatch := fun d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1
        subst hd1
        rw [hPh', hTrSelf, hAux.2.2]
        exact ⟨hTDM.1,
          fun p hp => hTDM.2.1 p (by
            cases next <;> simp only [SimSenderPhase.stage] at hNextStage hp <;> omega),
          fun p hp => hTDM.2.2.1 p (by cases next <;> exact hp),
          hTDM.2.2.2.1, hTDM.2.2.2.2.1, hAl0.1, hAl0.2, hTDM.2.2.2.2.2⟩
      waitFinalMatch := fun d1 sc e0 e1 h => by
        rw [hPh'] at h
        simpa only [hTrSelf] using hWF d1 sc e0 e1 h
      noEscapeRecv := fun hC => by simpa only [hTrSelf] using hNoEsc hC
      afterWaitRecvRot := fun hC j hj k hk side _ => by
        simpa only [hAux.2.2] using hOldNe.2.2.2.1 hC j hj k hk side
      rFailedAnyWitness := fun hC hF => by
        simpa only [hTrSelf] using hRFail hC (by simpa only [hTrSelf] using hF)
      corruptRecvDeltaOpened := fun hC hP => by
        simpa only [hTrSelf] using hCorDel hC (by simpa only [hTrSelf] using hP)
      pivotValid := fun hC j hj k hk => by
        simpa only [hTrSelf] using hPivot hC j hj k (by simpa only [hTrSelf] using hk)
      corruptRecvCoinOpenTrack := fun hC p hp => by
        simpa only [hTrSelf] using hCoinTrack hC p (by simpa only [hTrSelf] using hp)
      corruptRecvAudPassed := fun hC p hp hSt => by
        simpa only [hTrSelf] using hAudPass hC p hp (by rw [hPh'] at hSt; cases next <;> exact hSt)
      corruptRecvNoFailAfterAudit := fun hC hSt _ => by
        simpa only [hTrSelf] using hNoFail hC (by simpa only [hPh'] using hSt)
      corruptRecvVerZ := fun hC d1 hd1 j hj => by
        rw [hPh', hNextData, Option.some.injEq] at hd1
        subst hd1
        exact hVerZ hC j (by simpa only [hPh'] using hj)
      corruptRecvAlignMatch := fun hC d1 hd1 j hj1 hj2 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1
        subst hd1
        exact hCorAlign hC j hj1 (by simpa only [hTrSelf] using hj2)
      corruptRecvVerCirc := fun hC d1 hd1 g hg hgl => by
        rw [hPh', hNextData, Option.some.injEq] at hd1
        subst hd1
        exact hVerCirc hC g hg (by simpa only [hPh'] using hgl)
      corruptRecvNoEarlySub := fun hC hSt => hNoEarlySub hC (by simpa only [hPh'] using hSt)
      honestAudOpened := fun hNC p hp => by
        simpa only [hTrSelf] using hHonAud hNC p (by simpa only [hTrSelf] using hp)
      honestCSOpenDom := fun p hp v hv => by simpa only [hTrSelf] using hCSDom p hp v hv
      honestCRSync := fun hNC p hp _ => by
        simpa only [hAux.2.1, hTrSelf, hTrCR] using hOldNe.2.2.2.2 hNC p hp
      noEarlyEOpen := fun s0 d0 br sl hsl hSt =>
        hNoEarlyE s0 d0 br sl hsl (by simpa only [hPh'] using hSt)
      honestEOpened := fun d1 sc e0 e1 h => by
        rw [hPh'] at h
        simpa only [hTrSelf] using hHonE d1 sc e0 e1 h
      honestAlignOpenDom := fun hNC s0 d0 br j hj1 hj2 v hv => by
        simpa only [hTrSelf] using hHonAl hNC s0 d0 br j hj1 hj2 v hv
      honestEOpenDom := fun hNC s0 d0 br sl hsl v hv => by
        simpa only [hTrSelf] using hHonEDom hNC s0 d0 br sl hsl v hv }

/-! ### Sender phases `coinOpen`, `auditVerify`, `waitDelta`, `openAlign`, `verifyZ`,
  `verifyCirc` -/

private def coinOpenTrack (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (otId idx : ℕ)
    (cS : Bool) (d : SimSenderData) (sim s3 : ComOTSimState) (tr : SlotTrack) : SlotTrack :=
  let j := (decodePair κ idx).1
  let k := (decodePair κ idx).2
  let cBit := cS ^^ d.cRBits idx
  let rBank := sim.simHCom.hcom.bank (1 - sender)
  let tr1 : SlotTrack := { tr with sCS := Function.update tr.sCS idx cS, sOpenedCoin := idx + 1 }
  if (1 - sender) ∈ C then
    { tr1 with
      rFailedAny := tr1.rFailedAny ||
        ((rBank.bits (ySlot c κ otId j k cBit)).getD false !=
          (s3.simABits sender otId (rotIdx κ j k cBit)
            ((rBank.bits (bSlot c κ otId j k cBit)).getD false)).getD false)
      rBadBlock :=
        if (rBank.bits (ySlot c κ otId j k (!cBit))).getD false !=
            (s3.simABits sender otId (rotIdx κ j k (!cBit))
              ((rBank.bits (bSlot c κ otId j k (!cBit))).getD false)).getD false
        then Function.update tr1.rBadBlock j true else tr1.rBadBlock
      pivot := if (tr1.pivot j).isNone && recvSideSafe sim c κ sender otId j k (!cBit)
        then Function.update tr1.pivot j (some k) else tr1.pivot }
  else tr1

private theorem coinOpen_op_props {c κ otId idx : ℕ} (hidx : idx < numPairs κ)
    (cBit cS a0 a1 : Bool) (op0 : List ℕ → Option Bool) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let op' := Function.update (Function.update (Function.update op0
      [cSSlot c κ otId j k] (some cS)) [a0Slot c κ otId j k cBit] (some a0))
      [a1Slot c κ otId j k cBit] (some a1)
    op' [cSSlot c κ otId j k] = some cS ∧ op' [a0Slot c κ otId j k cBit] = some a0 ∧
    op' [a1Slot c κ otId j k cBit] = some a1 ∧
    (∀ l : List ℕ, l.length ≠ 1 → op' l = op0 l) ∧
    (∀ p' < numPairs κ, p' ≠ idx →
      op' [cSSlot c κ otId (p' / privRep κ) (p' % privRep κ)] =
        op0 [cSSlot c κ otId (p' / privRep κ) (p' % privRep κ)] ∧
      ∀ s' b', op' [aSlot c κ otId (p' / privRep κ) (p' % privRep κ) s' b'] =
        op0 [aSlot c κ otId (p' / privRep κ) (p' % privRep κ) s' b']) := by
  intro j k op'
  have hd := decodePair_lt hidx
  have hC1 : [cSSlot c κ otId j k] ≠ [a1Slot c κ otId j k cBit] := fun h =>
    cSSlot_ne_aSlot_any (b := true) hd.1 hd.2 (List.cons.inj h).1
  have hC0 : [cSSlot c κ otId j k] ≠ [a0Slot c κ otId j k cBit] := fun h =>
    cSSlot_ne_aSlot_any (b := false) hd.1 hd.2 (List.cons.inj h).1
  have h01 : [a0Slot c κ otId j k cBit] ≠ [a1Slot c κ otId j k cBit] := fun h =>
    a0Slot_ne_a1Slot c κ otId j k cBit (List.cons.inj h).1
  refine ⟨by
      dsimp only [op']
      update_simp,
    by
      dsimp only [op']
      update_simp,
    by
      dsimp only [op']
      update_simp,
    fun l hl => by
      have hne : ∀ x, l ≠ [x] := fun x h => hl (h ▸ rfl)
      have hne1 := hne (a1Slot c κ otId j k cBit)
      have hne0 := hne (a0Slot c κ otId j k cBit)
      have hneC := hne (cSSlot c κ otId j k)
      dsimp only [op']
      update_simp,
    fun p' hp' hne => ?_⟩
  have hd' := decodePair_lt hp'
  refine ⟨by simp only [op',
      Function.update_of_ne (show [cSSlot c κ otId (p' / privRep κ) (p' % privRep κ)] ≠
        [a1Slot c κ otId j k cBit] from fun h =>
          cSSlot_ne_aSlot_any (b := true) hd.1 hd.2 (List.cons.inj h).1),
      Function.update_of_ne (show [cSSlot c κ otId (p' / privRep κ) (p' % privRep κ)] ≠
        [a0Slot c κ otId j k cBit] from fun h =>
          cSSlot_ne_aSlot_any (b := false) hd.1 hd.2 (List.cons.inj h).1),
      Function.update_of_ne (show [cSSlot c κ otId (p' / privRep κ) (p' % privRep κ)] ≠
        [cSSlot c κ otId j k] from fun h =>
          cSSlot_ne_of_pairIdx_ne hp' hidx hne (List.cons.inj h).1)],
    fun s' b' => by simp only [op',
      Function.update_of_ne (show [aSlot c κ otId (p' / privRep κ) (p' % privRep κ) s' b'] ≠
        [a1Slot c κ otId j k cBit] from fun h =>
          aSlot_ne_of_pairIdx_ne (b2 := true) hp' hidx hne (List.cons.inj h).1),
      Function.update_of_ne (show [aSlot c κ otId (p' / privRep κ) (p' % privRep κ) s' b'] ≠
        [a0Slot c κ otId j k cBit] from fun h =>
          aSlot_ne_of_pairIdx_ne (b2 := false) hp' hidx hne (List.cons.inj h).1),
      Function.update_of_ne (show [aSlot c κ otId (p' / privRep κ) (p' % privRep κ) s' b'] ≠
        [cSSlot c κ otId j k] from fun h =>
          (cSSlot_ne_aSlot_any hd'.1 hd'.2).symm (List.cons.inj h).1)]⟩

private theorem openSlot_bank_self (s : ComOTSimState) (p : Fin 2) (l : List ℕ) (v : Bool) :
    (s.openSlot p l v).simHCom.hcom.bank p =
      { s.simHCom.hcom.bank p with
        opened := Function.update (s.simHCom.hcom.bank p).opened l (some v) } := by
  simp [ComOTSimState.openSlot, ComOTSimState.setBank]

private theorem openSlot_bank_ne (s : ComOTSimState) {p q : Fin 2} (hq : q ≠ p)
    (l : List ℕ) (v : Bool) :
    (s.openSlot p l v).simHCom.hcom.bank q = s.simHCom.hcom.bank q := by
  simp [ComOTSimState.openSlot, ComOTSimState.setBank, Function.update_of_ne hq]

private theorem goodInv_senderStep_coinOpen {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim s3 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .coinOpen d idx) (cS a0 a1 : Bool)
    (hS3Aux : s3.simHCom = sim.simHCom ∧ s3.simFOT = sim.simFOT ∧
      s3.simSender = sim.simSender ∧ s3.simRecv = sim.simRecv ∧
      s3.simSenderAnn = sim.simSenderAnn ∧ s3.simRecvAnn = sim.simRecvAnn ∧
      s3.simSentCoinR = sim.simSentCoinR)
    (hAB_a0 : s3.simABits sender otId (rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2
      (cS ^^ d.cRBits idx)) false = some a0)
    (hAB_a1 : s3.simABits sender otId (rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2
      (cS ^^ d.cRBits idx)) true = some a1)
    (hAB_surv : (1 - sender) ∈ C →
      (s3.simABits sender otId (rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2
        (!(cS ^^ d.cRBits idx)))
        (((sim.simHCom.hcom.bank (1 - sender)).bits (bSlot (cap κ) κ otId (decodePair κ idx).1
          (decodePair κ idx).2 (!(cS ^^ d.cRBits idx)))).getD false)).isSome = true)
    (hAB_ext : ∀ s1 ot1 r1 b1, (sim.simABits s1 ot1 r1 b1).isSome = true →
      s3.simABits s1 ot1 r1 b1 = sim.simABits s1 ot1 r1 b1)
    (hAB_dom : ∀ s1 ot1 r1 b1, s3.simABits s1 ot1 r1 b1 ≠ sim.simABits s1 ot1 r1 b1 →
      s1 = sender ∧ ot1 = otId ∧
      (r1 = rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 (cS ^^ d.cRBits idx) ∨
        ((1 - sender) ∈ C ∧
          r1 = rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 (!(cS ^^ d.cRBits idx)) ∧
          b1 = ((sim.simHCom.hcom.bank (1 - sender)).bits (bSlot (cap κ) κ otId
            (decodePair κ idx).1 (decodePair κ idx).2 (!(cS ^^ d.cRBits idx)))).getD false))) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let cBit := cS ^^ d.cRBits idx
    let s4 := ((s3.openSlot sender [cSSlot (cap κ) κ otId j k] cS).openSlot
      sender [a0Slot (cap κ) κ otId j k cBit] a0).openSlot
      sender [a1Slot (cap κ) κ otId j k cBit] a1
    let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
    let next := if idx + 1 < numPairs κ then .coinOpen d' (idx + 1) else .auditVerify d' 0
    let tr' := coinOpenTrack C (cap κ) κ sender otId idx cS d sim s3 (track sender otId)
    ((1 - sender) ∈ C → escapeRecv κ tr' = false) →
    GoodInv C cap otCap κ (s4.setSender sender otId next) ideal (track.set sender otId tr') := by
  intro j k cBit s4 d' next tr' hNoEsc
  obtain ⟨h3H, h3F, h3S, h3R, h3SA, h3RA, h3CR⟩ := hS3Aux
  let sim' := s4.setSender sender otId next
  let rB := sim.simHCom.hcom.bank (1 - sender)
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hS0.idxBounds
  have hdec := decodePair_lt hidx
  have hCoin0 : (track sender otId).sOpenedCoin = idx := by simpa [hph] using hS0.sOpenedCoinEq
  have hAl0 : (track sender otId).sOpenedAlign = 1 := by simpa [hph] using hS0.sOpenedAlignEq
  have hE0 : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  have hCRIdx : d.cRBits idx = (track sender otId).sCR idx :=
    hT0.2.1 idx (by simp [hph, SimSenderPhase.stage, hidx])
  let op0 := (sim.simHCom.hcom.bank sender).opened
  let op' := Function.update (Function.update (Function.update op0
    [cSSlot (cap κ) κ otId j k] (some cS)) [a0Slot (cap κ) κ otId j k cBit] (some a0))
    [a1Slot (cap κ) κ otId j k cBit] (some a1)
  have hBankSelf : sim'.simHCom.hcom.bank sender =
      { sim.simHCom.hcom.bank sender with opened := op' } := by
    simp only [sim', s4, ComOTSimState.setSender, openSlot_bank_self, h3H, op', op0]
  have hOpF := congrFun (congrArg HComState.opened hBankSelf)
  have hBankOther : ∀ q ≠ sender, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q :=
    fun q hq => by simp only [sim', s4, ComOTSimState.setSender, openSlot_bank_ne _ hq, h3H]
  have hRB := hBankOther (1 - sender) (by omega)
  have hFOTEq : sim'.simFOT = sim.simFOT := h3F
  have hABEq : sim'.simABits = s3.simABits := rfl
  obtain ⟨hOpCS, hOpA0, hOpA1, hOpNeLen1, hOpOld⟩ :=
    coinOpen_op_props (c := cap κ) (otId := otId) hidx cBit cS a0 a1 op0
  obtain ⟨hTrCS, hTrOpen, hTrCR, hTrAl, hTrE, hTrAlZ⟩ :
      tr'.sCS = Function.update (track sender otId).sCS idx cS ∧ tr'.sOpenedCoin = idx + 1 ∧
      tr'.sCR = (track sender otId).sCR ∧ tr'.sOpenedAlign = 1 ∧ tr'.sOpenedE = false ∧
      (tr'.sAlign0 0 = false ∧ tr'.sAlign1 0 = false) := by
    dsimp only [tr', coinOpenTrack]
    split_ifs <;> exact ⟨rfl, rfl, rfl, hAl0, hE0, hS0.sAlignZero⟩
  have hABOther : ∀ p' < idx, ∀ side' β,
      s3.simABits sender otId (rotIdx κ (p' / privRep κ) (p' % privRep κ) side') β =
      sim.simABits sender otId (rotIdx κ (p' / privRep κ) (p' % privRep κ) side') β :=
    fun p' hp' _ _ => by_contra fun hne => by
      obtain ⟨_, _, hr | ⟨_, hr, _⟩⟩ := hAB_dom _ _ _ _ hne <;>
        exact absurd ((pairIdx_div_mod κ p').symm.trans (rotIdx_eq_decodePair hr).1)
          (Nat.ne_of_lt hp')
  have hNP : next ≠ .aborted ∧ next.data? = some d' ∧ (5 ≤ next.stage ∧ next.stage ≤ 6) ∧
      senderRotLim κ next = numRots κ ∧ senderCSLim κ next = numPairs κ ∧
      senderIdxOk (cap κ) κ next ∧ senderCoinEq κ tr' next ∧ senderAlEq κ tr' next ∧
      senderEEq tr' next ∧ (∀ p, ¬senderDeltaCond κ p next) ∧ (∀ p, ¬senderAudCond p next) ∧
      (∀ d1 sc e0 e1, next ≠ .waitFinal d1 sc e0 e1) ∧
      senderVerZLim κ next = 0 ∧ senderVerCircLim κ next = 0 := by
    dsimp only [next]
    split_ifs with hlt <;>
      refine ⟨by simp, rfl, by simp [SimSenderPhase.stage], rfl, rfl, ?_, ?_, hTrAl, hTrE,
        fun _ => by simp [senderDeltaCond, SimSenderPhase.stage],
        fun _ => by simp [senderAudCond, SimSenderPhase.stage],
        fun _ _ _ _ => by simp, rfl, rfl⟩ <;>
      first | exact hlt | exact hTrOpen | exact numPairs_pos κ | exact hTrOpen.trans (by omega)
  have hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simSender s1 ot1 = sim.simSender s1 ot1 :=
    fun s1 ot1 h => (setSender_ne s4 sender s1 otId ot1 next h).trans (congrFun (congrFun h3S _) _)
  refine goodInv_sender_openStep (sim' := sim') hInv hs hot (next := next) (tr' := tr') (op' := op')
    (by simp [hph]) hNP.1 (by simp [sim', ComOTSimState.setSender]) hPhNe
    (by simpa [hph, senderRotLim] using hNP.2.2.2.1)
    (by simpa [hph, senderCSLim] using hNP.2.2.2.2.1)
    ⟨h3R, h3SA, h3RA, h3CR, hFOTEq, by simp [sim', s4, ComOTSimState.setSender,
      ComOTSimState.openSlot, ComOTSimState.setBank, h3H]⟩ hBankSelf hBankOther
    ((((SenderOpenMeta.refl (cap κ) κ otId op0).step_single (cSSlot_in_senderWindow hdec.1 hdec.2))
      |>.step_single (aSlot_in_senderWindow hdec.1 hdec.2 cBit false)).step_single
      (aSlot_in_senderWindow hdec.1 hdec.2 cBit true))
    (fun s1 ot1 hne => funext fun r1 => funext fun b1 => by_contra fun hD =>
      let ⟨h1, h2, _⟩ := hAB_dom s1 ot1 r1 b1 hD
      hne.elim (· h1) (· h2))
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ => rfl⟩ ?fot ?slot ?rtrack
  case fot =>
    refine hInv.fotRel.of_sender_open hs (by simp [hph, senderRotLim]) (by simp [hph])
      (by simp [sim', ComOTSimState.setSender]) hNP.2.2.2.1 hPhNe ⟨hFOTEq, h3R⟩ hAB_ext
      fun d' hd' ot' hot' j' hj' k' hk' side' β hSome => by
      have hLtIdx (p) (hp : p ≤ idx) : p < (track.set sender otId tr' sender otId).sOpenedCoin :=
        Nat.lt_of_le_of_lt hp (by simp [MidTrack.set, hTrOpen])
      by_cases hSame : s3.simABits d' ot' (rotIdx κ j' k' side') β =
          sim.simABits d' ot' (rotIdx κ j' k' side') β
      · rcases hInv.fotRel.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β
            (hSame ▸ hSome) with h1 | ⟨h2, h3⟩
        · exact Or.inl (by simpa only [hFOTEq] using h1)
        · by_cases hEq : d' = sender ∧ ot' = otId
          · rcases hEq with ⟨rfl, rfl⟩
            have hnePair : pairIdx κ j' k' ≠ idx := by omega
            exact Or.inr ⟨hLtIdx _ (by omega), by
              simp only [MidTrack.set, Function.update_self, hTrCS, hTrCR]
              update_simp using
                h3.imp id fun ⟨hC', hSide, hβ⟩ => ⟨hC', hSide, hRB.symm ▸ hβ⟩⟩
          · exact Or.inr (MidTrack.set_ne track sender d' otId ot' tr' (not_and_or.mp hEq) ▸
              ⟨h2, h3.imp id fun ⟨hC', hSide, hβ⟩ =>
                ⟨hC', hSide, by simpa only [hBankOther (1 - d') (fun h => hs (h ▸ hC'))] using hβ⟩⟩)
      · obtain ⟨rfl, rfl, hr | ⟨hC', hr, hβ⟩⟩ := hAB_dom _ _ _ _ hSame <;>
          obtain ⟨hp', hs'⟩ := rotIdx_eq_decodePair hr
        · exact Or.inr ⟨hLtIdx _ (by omega),
            Or.inl (by simp [MidTrack.set, hTrCS, hTrCR, hp', ← hCRIdx, hs'])⟩
        · obtain ⟨hjEq, hkEq⟩ := Prod.mk.inj
            (by simpa only [decodePair_pairIdx hk'] using congrArg (decodePair κ) hp')
          exact Or.inr ⟨hLtIdx _ (by omega), Or.inr ⟨hC',
            by simp [MidTrack.set, hTrCS, hTrCR, hp', ← hCRIdx, hs'],
            by simpa only [hRB, hjEq, hkEq, hs'] using hβ⟩⟩
  case slot =>
    refine hS0.of_step (sim' := sim') (d := d) (d' := d') (next := next) (tr' := tr')
      (by simp [hph, SimSenderPhase.data?]) (by simp [hph, SimSenderPhase.stage])
      (by simp [sim', ComOTSimState.setSender]) hNP.2.1 ⟨by omega, by omega⟩
      ⟨congrFun (congrFun h3SA sender) otId, congrFun (congrFun h3CR sender) otId, hRB⟩
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hTrCR hNP.2.2.2.2.2.1 hNP.2.2.2.2.2.2.1
      hNP.2.2.2.2.2.2.2.1 hNP.2.2.2.2.2.2.2.2.1 hTrAlZ
      ⟨fun p hp => (eq_or_ne p idx).elim (fun hpe => hpe ▸ by simp [d', hTrCS]) fun hpe => by
          simpa only [d', hTrCS, Function.update_of_ne hpe] using hT0.1 p (by omega),
       fun p hp => hTrCR.symm ▸ hT0.2.1 p (by simp [hph, SimSenderPhase.stage, hp]),
       fun p hp => absurd hp (hNP.2.2.2.2.2.2.2.2.2.1 p),
       hT0.2.2.2.1, hT0.2.2.2.2.1, fun _ _ h => by omega⟩
      (fun d1 sc e0 e1 h => absurd h (hNP.2.2.2.2.2.2.2.2.2.2.2.1 d1 sc e0 e1)) hNoEsc
      (fun hC hF => by
        simp only [tr', coinOpenTrack, hC, ↓reduceIte, Bool.or_eq_true, bne_iff_ne] at hF
        exact hF.elim (fun hOld =>
          let ⟨p', hp', hNe⟩ := hS0.rFailedAnyWitness hC hOld
          ⟨p', by omega, by simpa only [hTrCS, hTrCR, hRB, hABEq, hABOther p' (by omega),
            Function.update_of_ne (show p' ≠ idx by omega)] using hNe⟩)
          fun hNew => ⟨idx, by omega, fun hEq => hNew (Eq.symm (by
            simpa only [hTrCS, hTrCR, Function.update_self, ← hCRIdx, hRB, hABEq,
              Option.getD_some] using congrArg (Option.getD · false) hEq))⟩)
      (fun _ hP => by rcases hP with h | h <;> simp [hTrAl, hTrE] at h)
      (fun hC j' hj' k' hk' => by
        have hOldP (h : (track sender otId).pivot j' = some k') : k' < privRep κ ∧
            pairIdx κ j' k' < tr'.sOpenedCoin ∧
            recvSideSafe sim' (cap κ) κ sender otId j' k' (trSurv κ tr' j' k') = true :=
          let ⟨hkLt, hpLt, hSafe⟩ := hS0.pivotValid hC j' hj' k' h
          ⟨hkLt, by omega, by simpa only [trSurv, hTrCS, hTrCR, recvSideSafe, hRB, hFOTEq,
            Function.update_of_ne (show pairIdx κ j' k' ≠ idx by omega)] using hSafe⟩
        simp only [tr', coinOpenTrack, hC, ↓reduceIte] at hk'
        split_ifs at hk' with hNew
        · by_cases hjEq : j' = idx / privRep κ
          · subst hjEq
            simp only [Function.update_self, Option.some.injEq] at hk'
            subst hk'
            exact ⟨hdec.2, by simpa only [pairIdx_div_mod, hTrOpen] using Nat.lt_succ_self idx, by
              simpa only [trSurv, hTrCS, hTrCR, pairIdx_div_mod, Function.update_self, ← hCRIdx,
                recvSideSafe, hRB, hFOTEq] using (Bool.and_eq_true _ _).mp hNew |>.2⟩
          · exact hOldP (by simpa only [Function.update_of_ne hjEq] using hk')
        · exact hOldP hk')
      (fun hC p' hp' => by
        rw [hRB, hABEq]
        by_cases hpe : p' = idx
        · subst p'
          simp only [hTrCS, hTrCR, Function.update_self, ← hCRIdx]
          let bA := (rB.bits (bSlot (cap κ) κ otId j k cBit)).getD false
          have hAudS : (s3.simABits sender otId (rotIdx κ j k cBit) bA).isSome = true := by
            cases bA <;> simp [j, k, cBit, hAB_a0, hAB_a1]
          exact ⟨by simp [hAB_a0], by simp [hAB_a1], hAB_surv hC,
            fun hNF => eq_some_of_isSome_getD hAudS (bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp
              (by simpa only [tr', coinOpenTrack, hC, ↓reduceIte] using hNF)).2).symm,
            fun hNB => eq_some_of_isSome_getD (hAB_surv hC) (by_contra fun hne => by
              simp only [tr', coinOpenTrack, hC, ↓reduceIte, bne_iff_ne.mpr (Ne.symm hne),
                Function.update_self, Bool.true_eq_false] at hNB)⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hS0.corruptRecvCoinOpenTrack hC p' (by omega)
          simp only [hTrCS, hTrCR, Function.update_of_ne hpe, hABOther p' (by omega)]
          exact ⟨h1, h2, h3, fun hNF => h4 (Bool.or_eq_false_iff.mp
            (by simpa only [tr', coinOpenTrack, hC, ↓reduceIte] using hNF)).1, fun hNB => h5 (by
              simp only [tr', coinOpenTrack, hC, ↓reduceIte] at hNB
              split_ifs at hNB
              · exact (eq_or_ne (p' / privRep κ) (idx / privRep κ)).elim
                  (fun hje => by simp [hje] at hNB) fun hje => by
                    rwa [Function.update_of_ne hje] at hNB
              · exact hNB)⟩)
      (fun _ p _ h => absurd h (hNP.2.2.2.2.2.2.2.2.2.2.1 p)) (fun _ h => by omega)
      (fun _ _ h => by simp [hNP.2.2.2.2.2.2.2.2.2.2.2.2.1] at h) (fun _ _ _ h => by omega)
      (fun _ _ _ h => by simp [hNP.2.2.2.2.2.2.2.2.2.2.2.2.2] at h)
      (fun hC _ => hS0.corruptRecvNoEarlySub hC (by simp [hph, SimSenderPhase.stage]))
      (fun hNC p' hp' => by
        simp only [hOpF, hABEq]
        exact (eq_or_ne p' idx).elim (fun hpe => hpe ▸ by
          simpa only [hTrCS, hTrCR, Function.update_self, ← hCRIdx] using
            ⟨hOpCS, ⟨a0, hAB_a0, hOpA0⟩, ⟨a1, hAB_a1, hOpA1⟩⟩) fun hpe =>
          let ⟨h1, ⟨x0, h2a, h2b⟩, ⟨x1, h3a, h3b⟩⟩ := hS0.honestAudOpened hNC p' (by omega)
          let ho := hOpOld p' (by omega) hpe
          by simpa only [hTrCS, hTrCR, Function.update_of_ne hpe] using
            ⟨ho.1.trans h1, ⟨x0, (hABOther p' (by omega) _ _).trans h2a, (ho.2 _ false).trans h2b⟩,
              ⟨x1, (hABOther p' (by omega) _ _).trans h3a, (ho.2 _ true).trans h3b⟩⟩)
      (fun p' hp' v hv => by
        rw [hTrOpen, hTrCS]
        exact (eq_or_ne p' idx).elim (fun hpe => hpe ▸ ⟨by omega, Option.some.inj
          (hOpCS.symm.trans ((hOpF _).symm.trans (hpe ▸ hv))) |>.symm ▸ by simp⟩) fun hpe =>
          let ho := hS0.honestCSOpenDom p' hp' v
            ((hOpOld p' hp' hpe).1.symm.trans ((hOpF _).symm.trans hv))
          ⟨Nat.lt_succ_of_lt (hCoin0 ▸ ho.1), by simpa only [Function.update_of_ne hpe] using ho.2⟩)
      (fun s0 d0 br sl hsl _ => (hOpF _).trans ((hOpNeLen1 _ eOpenList_length_ne_one).trans
        (hS0.noEarlyEOpen s0 d0 br sl hsl (by simp [hph, SimSenderPhase.stage]))))
      (fun d1 sc e0 e1 h => absurd h (hNP.2.2.2.2.2.2.2.2.2.2.2.1 d1 sc e0 e1))
      (fun hNC _ _ _ _ hj _ _ hv => absurd (hS0.honestAlignOpenDom hNC _ _ _ _ hj (by assumption)
        _ ((hOpNeLen1 _ alignList_length_ne_one).symm.trans ((hOpF _).symm.trans hv))).1 (by omega))
      (fun h _ _ _ _ l _ v => absurd (hS0.honestEOpenDom h _ _ _ _ l _
      ((hOpNeLen1 _ eOpenList_length_ne_one).symm.trans ((hOpF _).symm.trans v))).1 (by simp [hE0]))
  case rtrack =>
    intro hNC
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega,
      fun p hp => ⟨by simp [hTrCS, Function.update_of_ne (show p ≠ idx by omega)],
        congrFun hTrCR p⟩, fun _ => hE0,
      ⟨by simp [hph, SimSenderPhase.stage], by simp [hph, SimSenderPhase.data?]⟩,
      fun _ _ _ _ _ _ _ hv => (hOpNeLen1 _ alignList_length_ne_one).trans hv⟩ <;>
      simp [tr', coinOpenTrack, hNC]

/-! ### Shared late-sender phase helpers (`auditVerify`, `waitDelta`, `openAlign`, `verifyZ`,
`verifyCirc`) -/

/-- Reused `SenderSlotInv` transition for mid-protocol phases `auditVerify`, `waitDelta`,
`openAlign`, `verifyZ`, and `verifyCirc` (stages 6..11, `sOpenedCoin = numPairs κ`,
`sOpenedE = false`). -/
private theorem SenderSlotInv.of_mid_step {C : Finset (Fin 2)} {c oc κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hS0 : SenderSlotInv C c oc κ sender otId sim ideal track)
    {d d' : SimSenderData} {next : SimSenderPhase} {tr' : SlotTrack}
    (hOldData : (sim.simSender sender otId).data? = some d)
    (hOldStage : 6 ≤ (sim.simSender sender otId).stage ∧ (sim.simSender sender otId).stage ≤ 10)
    (hPh' : sim'.simSender sender otId = next)
    (hNextData : next.data? = some d') (hNextStage : 6 ≤ next.stage ∧ next.stage ≤ 11)
    (hAux : sim'.simSenderAnn sender otId = sim.simSenderAnn sender otId ∧
      sim'.simSentCoinR sender otId = sim.simSentCoinR sender otId ∧
      sim'.simABits sender otId = sim.simABits sender otId ∧
      sim'.simHCom.hcom.bank (1 - sender) = sim.simHCom.hcom.bank (1 - sender) ∧
      sim'.simHCom.andSlots (1 - sender) = sim.simHCom.andSlots (1 - sender) ∧
      (∀ j k side, sim'.simFOT sender ⟨otId, j, k, side⟩ = sim.simFOT sender ⟨otId, j, k, side⟩))
    (hSubEq : d'.slot0 = d.slot0 ∧ d'.slot1 = d.slot1 ∧ d'.slotOut = d.slotOut ∧
      d'.cSBits = d.cSBits ∧ d'.cRBits = d.cRBits ∧ d'.align0 0 = false ∧ d'.align1 0 = false)
    (hTrKeep : tr'.sOpenedCoin = numPairs κ ∧ tr'.sOpenedE = false ∧
      tr'.sCS = (track sender otId).sCS ∧ tr'.sCR = (track sender otId).sCR ∧
      tr'.sAlign0 0 = false ∧ tr'.sAlign1 0 = false ∧
      tr'.rFailedAny = (track sender otId).rFailedAny ∧
      tr'.rBadBlock = (track sender otId).rBadBlock ∧ tr'.pivot = (track sender otId).pivot)
    (hSBOpen1 : ∀ l : List ℕ, l.length = 1 →
      (sim'.simHCom.hcom.bank sender).opened l = (sim.simHCom.hcom.bank sender).opened l)
    (hSBOpenE : ∀ surv0 delta0 br sl, sl < c →
      (sim'.simHCom.hcom.bank sender).opened (eOpenList c κ otId surv0 delta0 br sl) =
      (sim.simHCom.hcom.bank sender).opened (eOpenList c κ otId surv0 delta0 br sl))
    (hIdx : senderIdxOk c κ next)
    (hAlEq : senderAlEq κ tr' next)
    (hDelta : ∀ pIdx, senderDeltaCond κ pIdx next →
      d'.deltaBits pIdx = tr'.sDelta pIdx ∧
      let (j, k) := decodePair κ pIdx
      (sim.simHCom.hcom.bank (1 - sender)).opened [bSlot c κ otId j k (trSurv κ tr' j k),
        uSlot c κ otId] = some (tr'.sDelta pIdx))
    (hAlMatch : ∀ j, 1 ≤ j → j < tr'.sOpenedAlign →
      d'.align0 j = tr'.sAlign0 j ∧ d'.align1 j = tr'.sAlign1 j)
    (hCorDelta : (1 - sender) ∈ C → 1 < tr'.sOpenedAlign → ∀ pIdx < numPairs κ,
      let (j, k) := decodePair κ pIdx
      (sim.simHCom.hcom.bank (1 - sender)).opened [bSlot c κ otId j k (trSurv κ tr' j k),
        uSlot c κ otId] = some (tr'.sDelta pIdx))
    (hAud : (1 - sender) ∈ C → ∀ pIdx < numPairs κ, senderAudCond pIdx next →
      let (j, k) := decodePair κ pIdx
      let aud := tr'.sCS pIdx ^^ tr'.sCR pIdx
      let rBank := sim.simHCom.hcom.bank (1 - sender)
      sim.simABits sender otId (rotIdx κ j k aud) ((rBank.bits (bSlot c κ otId j k aud)).getD
        false) =
        some ((rBank.bits (ySlot c κ otId j k aud)).getD false))
    (hNoFail : (1 - sender) ∈ C → 7 ≤ next.stage → tr'.rFailedAny = false)
    (hVerZ : (1 - sender) ∈ C → ∀ j < senderVerZLim κ next,
      let rBank := sim.simHCom.hcom.bank (1 - sender)
      let surv := survSide κ d'.cSBits d'.cRBits j
      (rBank.bits (zSlot c κ otId j)).isSome = true ∧
      rBank.opened (zCheckList c κ otId surv j (d'.align0 j) (d'.align1 j)) = some (d'.align0 j))
    (hCorAlign : (1 - sender) ∈ C → ∀ j, 1 ≤ j → j < tr'.sOpenedAlign →
      let uCom := ((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot c κ otId)).getD false
      (if uCom then d'.align1 j else d'.align0 j) =
        (simBlockABranch c κ sender otId j d' sim' ^^ simBlockABranch c κ sender otId 0 d' sim'))
    (hVerCirc : (1 - sender) ∈ C → ∀ g (hg : g < (majCircuit κ).gates.length),
      g < senderVerCircLim κ next →
      let r := 1 - sender
      let rBank := sim.simHCom.hcom.bank r
      let gate := (majCircuit κ).gates[g]'hg
      (rBank.bits (majWireSlot c κ otId gate.dst)).isSome = true ∧
      match gate with
      | .xor dst srcs const => rBank.opened (circXorList c κ otId dst srcs) = some const
      | .and dst a b =>
        sim.simHCom.andSlots r (majWireSlot c κ otId dst) =
          .verified (majWireSlot c κ otId a) (majWireSlot c κ otId b))
    (hHonAlign : (1 - sender) ∉ C → ∀ surv delta br j, 1 ≤ j → j < majWidth κ → ∀ v,
      (sim'.simHCom.hcom.bank sender).opened (alignList c κ otId surv delta br j) = some v →
      j < tr'.sOpenedAlign ∧
      ∃ br0, (∀ k < privRep κ,
        surv 0 k = trSurv κ tr' 0 k ∧ surv j k = trSurv κ tr' j k ∧
        (delta 0 k ^^ br) = (tr'.sDelta (pairIdx κ 0 k) ^^ br0) ∧
        (delta j k ^^ br) = (tr'.sDelta (pairIdx κ j k) ^^ br0)) ∧
      v = (if br0 then tr'.sAlign1 j else tr'.sAlign0 j)) :
    SenderSlotInv C c oc κ sender otId sim' ideal (track.set sender otId tr') := by
  have hOldCoin : (track sender otId).sOpenedCoin = numPairs κ := by
    have hEq := hS0.sOpenedCoinEq
    cases h0 : sim.simSender sender otId <;>
      simp only [h0, SimSenderPhase.stage] at hEq hOldStage <;> first | exact hEq | omega
  have hOldE : (track sender otId).sOpenedE = false := by
    have hEq := hS0.sOpenedEEq
    cases h0 : sim.simSender sender otId <;>
      simp only [h0, SimSenderPhase.stage] at hEq hOldStage <;> first | exact hEq | omega
  have hNotWF : ∀ d1 sc e0 e1, next ≠ .waitFinal d1 sc e0 e1 := fun d1 sc e0 e1 h => by
    subst h
    simp [SimSenderPhase.stage] at hNextStage
  have hT0 := hS0.trackDataMatch d hOldData
  exact hS0.of_step hOldData ⟨by omega, by omega⟩ hPh' hNextData ⟨by omega, by omega⟩
    ⟨hAux.1, hAux.2.1, hAux.2.2.2.1⟩ ⟨rfl, rfl, rfl, rfl⟩
    ⟨hSubEq.1, hSubEq.2.1, hSubEq.2.2.1⟩ hTrKeep.2.2.2.1
    hIdx
    (by cases next <;> simp only [SimSenderPhase.stage, senderCoinEq] at hNextStage ⊢ <;>
      first | exact hTrKeep.1 | omega)
    hAlEq
    (by cases next <;> simp only [SimSenderPhase.stage, senderEEq] at hNextStage ⊢ <;>
      first | exact hTrKeep.2.1 | omega)
    ⟨hTrKeep.2.2.2.2.1, hTrKeep.2.2.2.2.2.1⟩
    ⟨fun p hp => by
        rw [hSubEq.2.2.2.1, hTrKeep.2.2.1]
        exact hT0.1 p (by omega),
     fun p hp => by
        rw [hSubEq.2.2.2.2.1, hTrKeep.2.2.2.1]
        exact hT0.2.1 p (by cases h0 : sim.simSender sender otId <;>
          simp only [h0, SimSenderPhase.stage] at hOldStage ⊢ <;> omega),
     hDelta, hSubEq.2.2.2.2.2.1, hSubEq.2.2.2.2.2.2, hAlMatch⟩
    (fun d1 sc e0 e1 h => absurd h (hNotWF d1 sc e0 e1))
    (fun hC => by
      have hEq : escapeRecv κ tr' = escapeRecv κ (track sender otId) := by
        simp only [escapeRecv, rBadCount, missingPivot, remFlip, hTrKeep.1, hOldCoin,
          hTrKeep.2.2.2.2.2.2.1, hTrKeep.2.2.2.2.2.2.2.1, hTrKeep.2.2.2.2.2.2.2.2]
        rfl
      exact hEq ▸ hS0.noEscapeRecv hC)
    (fun hC hF => by
      rw [hTrKeep.2.2.2.2.2.2.1] at hF
      dsimp only
      rw [hTrKeep.1, hTrKeep.2.2.1, hTrKeep.2.2.2.1, hAux.2.2.1, hAux.2.2.2.1]
      simpa only [hOldCoin] using hS0.rFailedAnyWitness hC hF)
    (fun hC hP => by
      rw [hAux.2.2.2.1]
      exact hCorDelta hC (by simpa [hTrKeep.2.1] using hP))
    (fun hC j hj k hk => by
      obtain ⟨hkLt, hpLt, hSafe⟩ := hS0.pivotValid hC j hj k (hTrKeep.2.2.2.2.2.2.2.2 ▸ hk)
      refine ⟨hkLt, by omega, ?_⟩
      simpa only [trSurv, hTrKeep.2.2.1, hTrKeep.2.2.2.1, recvSideSafe, hAux.2.2.2.1,
        hAux.2.2.2.2.2] using hSafe)
    (fun hC p hp => by
      dsimp only
      rw [hTrKeep.2.2.1, hTrKeep.2.2.2.1, hTrKeep.2.2.2.2.2.2.1, hTrKeep.2.2.2.2.2.2.2.1,
        hAux.2.2.1, hAux.2.2.2.1]
      exact hS0.corruptRecvCoinOpenTrack hC p (by omega))
    (fun hC p hp hSt => by
      dsimp only
      rw [hAux.2.2.1, hAux.2.2.2.1]
      exact hAud hC p hp hSt)
    hNoFail
    (fun hC j hj => by simpa only [hAux.2.2.2.1] using hVerZ hC j hj)
    (fun hC j hj1 hj2 => by simpa only [hAux.2.2.2.1] using hCorAlign hC j hj1 hj2)
    (fun hC g hg hgl => by
      dsimp only
      rw [hAux.2.2.2.1, hAux.2.2.2.2.1]
      exact hVerCirc hC g hg hgl)
    (fun hC _ => hS0.corruptRecvNoEarlySub hC (by omega))
    (fun hNC p hp => by
      dsimp only
      rw [hTrKeep.2.2.1, hTrKeep.2.2.2.1, hAux.2.2.1]
      obtain ⟨h1, ⟨a0, h2a, h2b⟩, ⟨a1, h3a, h3b⟩⟩ := hS0.honestAudOpened hNC p (by omega)
      exact ⟨(hSBOpen1 _ rfl).trans h1, ⟨a0, h2a, (hSBOpen1 _ rfl).trans h2b⟩,
        ⟨a1, h3a, (hSBOpen1 _ rfl).trans h3b⟩⟩)
    (fun p hp v hv => by
      rw [hTrKeep.1, hTrKeep.2.2.1]
      simpa only [hOldCoin] using hS0.honestCSOpenDom p hp v ((hSBOpen1 _ rfl).symm.trans hv))
    (fun s0 d0 br sl hsl _ => (hSBOpenE s0 d0 br sl hsl).trans
      (hS0.noEarlyEOpen s0 d0 br sl hsl (by omega)))
    (fun d1 sc e0 e1 h => absurd h (hNotWF d1 sc e0 e1))
    hHonAlign
    (fun hNC s0 d0 br sl hsl v hv => by
      obtain ⟨h1, _⟩ := hS0.honestEOpenDom hNC s0 d0 br sl hsl v
        ((hSBOpenE s0 d0 br sl hsl).symm.trans hv)
      simp [hOldE] at h1)

private theorem goodInv_senderStep_auditVerify {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ} {bVal yVal : Bool}
    (hph : sim.simSender sender otId = .auditVerify d idx)
    (hBOp : (sim.simHCom.hcom.bank (1 - sender)).opened
      [bSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2
        (d.cSBits idx ^^ d.cRBits idx)] = some bVal)
    (hYOp : (sim.simHCom.hcom.bank (1 - sender)).opened
      [ySlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2
        (d.cSBits idx ^^ d.cRBits idx)] = some yVal)
    (hMatch : yVal = (sim.simABits sender otId
      (rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 (d.cSBits idx ^^ d.cRBits idx))
      bVal).getD false) :
    let next := if idx + 1 < numPairs κ then .auditVerify d (idx + 1) else .waitDelta d 0
    GoodInv C cap otCap κ (sim.setSender sender otId next) ideal track := by
  intro next
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hS0.idxBounds
  have hCoin : (track sender otId).sOpenedCoin = numPairs κ := by
    simpa [hph] using hS0.sOpenedCoinEq
  have hAl1 : (track sender otId).sOpenedAlign = 1 := by simpa [hph] using hS0.sOpenedAlignEq
  have hE0 : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  have hAudEq : ∀ hC : (1 - sender) ∈ C, ∀ p < idx + 1,
      let (j, k) := decodePair κ p
      let aud := (track sender otId).sCS p ^^ (track sender otId).sCR p
      let rBank := sim.simHCom.hcom.bank (1 - sender)
      sim.simABits sender otId (rotIdx κ j k aud)
        ((rBank.bits (bSlot (cap κ) κ otId j k aud)).getD false) =
      some ((rBank.bits (ySlot (cap κ) κ otId j k aud)).getD false) := fun hC p hp => by
    by_cases hpe : p = idx
    · subst p
      have hcs : d.cSBits idx = (track sender otId).sCS idx := hT0.1 idx (by omega)
      have hcr : d.cRBits idx = (track sender otId).sCR idx :=
        hT0.2.1 idx (by simp [hph, SimSenderPhase.stage, hidx])
      obtain ⟨hbAll, hbXor⟩ := (hInv.bankRel (1 - sender)).corruptOpenedXor hC _ _ hBOp
      obtain ⟨hyAll, hyXor⟩ := (hInv.bankRel (1 - sender)).corruptOpenedXor hC _ _ hYOp
      simp only [HComState.allCommitted, List.all_cons, List.all_nil, Bool.and_true] at hbAll hyAll
      obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hbAll
      obtain ⟨yv, hyv⟩ := Option.isSome_iff_exists.mp hyAll
      simp only [xorBits, List.foldl_cons, List.foldl_nil, hbv, hyv, Option.getD_some,
        Bool.false_xor] at hbXor hyXor
      subst hbXor hyXor
      have hTrack := hS0.corruptRecvCoinOpenTrack hC idx (by omega)
      rw [hcs, hcr] at hbv hyv hMatch
      have hSome : (sim.simABits sender otId (rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2
          ((track sender otId).sCS idx ^^ (track sender otId).sCR idx)) bVal).isSome = true := by
        cases bVal
        · exact hTrack.1
        · exact hTrack.2.1
      simp only [hbv, hyv, Option.getD_some]
      exact eq_some_of_isSome_getD hSome hMatch.symm
    · exact hS0.corruptRecvAudPassed hC p (by omega) (by simp [hph, show p < idx by omega])
  have hNextProps : next ≠ .aborted ∧
      senderRotLim κ next = senderRotLim κ (sim.simSender sender otId) ∧
      senderCSLim κ next = senderCSLim κ (sim.simSender sender otId) ∧ next.data? = some d ∧
      (6 ≤ next.stage ∧ next.stage ≤ 11) ∧ senderIdxOk (cap κ) κ next ∧
      senderAlEq κ (track sender otId) next ∧ (∀ p, ¬senderDeltaCond κ p next) ∧
      (∀ p < numPairs κ, senderAudCond p next → p < idx + 1) ∧
      (7 ≤ next.stage → ¬(idx + 1 < numPairs κ)) ∧
      senderVerZLim κ next = 0 ∧ senderVerCircLim κ next = 0 := by
    dsimp only [next]
    split_ifs with hlt
    · exact ⟨by simp, by simp [hph, senderRotLim], by simp [hph, senderCSLim], rfl,
        by simp [SimSenderPhase.stage], hlt, hAl1, fun _ => by simp [senderDeltaCond,
        SimSenderPhase.stage], fun _ _ h => h, fun h => by simp [SimSenderPhase.stage] at h,
        rfl, rfl⟩
    · exact ⟨by simp, by simp [hph, senderRotLim], by simp [hph, senderCSLim], rfl,
        by simp [SimSenderPhase.stage], numPairs_pos κ, hAl1,
        fun _ => by simp [senderDeltaCond], fun _ hp _ => by omega,
        fun _ => hlt, rfl, rfl⟩
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_sender_purePhase hInv hs hot next (track sender otId) (by simp [hph])
    hNextProps.1 hNextProps.2.1 hNextProps.2.2.1 rfl (fun _ _ => ⟨rfl, rfl⟩) ?_
    (fun hr => (hInv.recvSlot sender hr otId hot).of_sender_latePhase hs
      ⟨by simp [hph, SimSenderPhase.stage], by simp [hph, SimSenderPhase.data?]⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact hS0.of_mid_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    (by simp [hph, SimSenderPhase.data?]) (by simp [hph, SimSenderPhase.stage])
    (by simp [ComOTSimState.setSender]) hNextProps.2.2.2.1 hNextProps.2.2.2.2.1
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, hT0.2.2.2.1,
      hT0.2.2.2.2.1⟩
    ⟨hCoin, hE0, rfl, rfl, hS0.sAlignZero.1, hS0.sAlignZero.2, rfl, rfl, rfl⟩
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    hNextProps.2.2.2.2.2.1 hNextProps.2.2.2.2.2.2.1
    (fun p h => absurd h (hNextProps.2.2.2.2.2.2.2.1 p))
    (fun _ _ h => by omega) (fun _ h => by omega)
    (fun hC p hp h => hAudEq hC p (hNextProps.2.2.2.2.2.2.2.2.1 p hp h))
    (fun hC hSt => by
      have hEnd := hNextProps.2.2.2.2.2.2.2.2.2.1 hSt
      by_contra hF
      obtain ⟨p, hp, hNe⟩ := hS0.rFailedAnyWitness hC (Bool.eq_true_of_not_eq_false hF)
      exact hNe (hAudEq hC p (by omega)))
    (fun _ _ h => by simp [hNextProps.2.2.2.2.2.2.2.2.2.2.1] at h) (fun _ _ _ h => by omega)
    (fun _ _ _ h => by simp [hNextProps.2.2.2.2.2.2.2.2.2.2.2] at h) hS0.honestAlignOpenDom

private theorem goodInv_senderStep_waitDelta {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ} {deltaVal : Bool}
    (hph : sim.simSender sender otId = .waitDelta d idx)
    (hDelOp : (sim.simHCom.hcom.bank (1 - sender)).opened
      [bSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2
        (!(d.cSBits idx ^^ d.cRBits idx)), uSlot (cap κ) κ otId] = some deltaVal) :
    let d' : SimSenderData := { d with deltaBits := Function.update d.deltaBits idx deltaVal }
    let next :=
      if idx + 1 < numPairs κ then .waitDelta d' (idx + 1)
      else if 1 < majWidth κ then .openAlign d' 1 else .verifyZ d' 0
    let tr' := { track sender otId with
      sDelta := Function.update (track sender otId).sDelta idx deltaVal }
    GoodInv C cap otCap κ (sim.setSender sender otId next) ideal (track.set sender otId tr') := by
  intro d' next tr'
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hS0.idxBounds
  have hCoin : (track sender otId).sOpenedCoin = numPairs κ := by
    simpa [hph] using hS0.sOpenedCoinEq
  have hAl1 : (track sender otId).sOpenedAlign = 1 := by simpa [hph] using hS0.sOpenedAlignEq
  have hE0 : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  have hDeltaEq : ∀ p < idx + 1, d'.deltaBits p = tr'.sDelta p ∧
      let (j, k) := decodePair κ p
      (sim.simHCom.hcom.bank (1 - sender)).opened [bSlot (cap κ) κ otId j k (trSurv κ tr' j k),
        uSlot (cap κ) κ otId] = some (tr'.sDelta p) := fun p hp => by
    by_cases hpe : p = idx
    · subst p
      have hcs : d.cSBits idx = (track sender otId).sCS idx := hT0.1 idx (by omega)
      have hcr : d.cRBits idx = (track sender otId).sCR idx :=
        hT0.2.1 idx (by simp [hph, SimSenderPhase.stage, hidx])
      refine ⟨by simp [d', tr'], ?_⟩
      dsimp only
      simp only [tr', Function.update_self, trSurv, pairIdx_div_mod, ← hcs, ← hcr]
      exact hDelOp
    · simp only [d', tr', Function.update_of_ne hpe]
      exact hT0.2.2.1 p (by simp [hph, show p < idx by omega])
  have hMW : 1 < majWidth κ ∨ majWidth κ = 1 := by
    unfold majWidth
    omega
  have hNextProps : next ≠ .aborted ∧
      senderRotLim κ next = senderRotLim κ (sim.simSender sender otId) ∧
      senderCSLim κ next = senderCSLim κ (sim.simSender sender otId) ∧ next.data? = some d' ∧
      (6 ≤ next.stage ∧ next.stage ≤ 11) ∧ senderIdxOk (cap κ) κ next ∧ senderAlEq κ tr' next ∧
      (∀ p, senderDeltaCond κ p next → p < idx + 1) ∧
      senderVerZLim κ next = 0 ∧ senderVerCircLim κ next = 0 := by
    dsimp only [next]
    split_ifs with h1 h2
    · exact ⟨by simp, by simp [hph, senderRotLim], by simp [hph, senderCSLim], rfl,
        by simp [SimSenderPhase.stage], h1, hAl1, fun _ h => h, rfl, rfl⟩
    · exact ⟨by simp, by simp [hph, senderRotLim], by simp [hph, senderCSLim], rfl,
        by simp [SimSenderPhase.stage], ⟨le_rfl, h2⟩, hAl1, fun _ h => by have := h.2; omega,
        rfl, rfl⟩
    · have hEq1 : majWidth κ = 1 := by omega
      exact ⟨by simp, by simp [hph, senderRotLim], by simp [hph, senderCSLim], rfl,
        by simp [SimSenderPhase.stage], by simp [senderIdxOk, hEq1],
        by simp [senderAlEq, tr', hAl1, hEq1], fun _ h => by have := h.2; omega, rfl, rfl⟩
  refine goodInv_sender_purePhase hInv hs hot next tr' (by simp [hph])
    hNextProps.1 hNextProps.2.1 hNextProps.2.2.1 rfl (fun _ _ => ⟨rfl, rfl⟩) ?_
    (fun hr => (hInv.recvSlot sender hr otId hot).of_sender_latePhase hs
      ⟨by simp [hph, SimSenderPhase.stage], by simp [hph, SimSenderPhase.data?]⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact hS0.of_mid_step (d := d) (d' := d') (next := next) (tr' := tr')
    (by simp [hph, SimSenderPhase.data?]) (by simp [hph, SimSenderPhase.stage])
    (by simp [ComOTSimState.setSender]) hNextProps.2.2.2.1 hNextProps.2.2.2.2.1
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, hT0.2.2.2.1,
      hT0.2.2.2.2.1⟩
    ⟨hCoin, hE0, rfl, rfl, hS0.sAlignZero.1, hS0.sAlignZero.2, rfl, rfl, rfl⟩
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    hNextProps.2.2.2.2.2.1 hNextProps.2.2.2.2.2.2.1
    (fun p h => hDeltaEq p (hNextProps.2.2.2.2.2.2.2.1 p h))
    (fun _ _ h => by dsimp only [tr'] at h; omega) (fun _ h => by dsimp only [tr'] at h; omega)
    (fun hC p hp _ => hS0.corruptRecvAudPassed hC p hp (by simp [hph, SimSenderPhase.stage]))
    (fun hC _ => hS0.corruptRecvNoFailAfterAudit hC (by simp [hph,
      SimSenderPhase.stage]) (by simp [hph]))
    (fun _ _ h => by simp [hNextProps.2.2.2.2.2.2.2.2.1] at h)
    (fun _ _ _ h => by dsimp only [tr'] at h; omega)
    (fun _ _ _ h => by simp [hNextProps.2.2.2.2.2.2.2.2.2] at h)
    (fun hNC surv delta br j hj1 hj2 v hv => by
      obtain ⟨h1, _⟩ := hS0.honestAlignOpenDom hNC surv delta br j hj1 hj2 v hv
      omega)

private theorem goodInv_senderStep_openAlign {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {j : ℕ} (d0 d1 : Bool)
    (hph : sim.simSender sender otId = .openAlign d j)
    (hCorAlign : (1 - sender) ∈ C →
      let uCom := ((sim.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
      (if uCom then d1 else d0) =
        (simBlockABranch (cap κ) κ sender otId j d sim ^^
          simBlockABranch (cap κ) κ sender otId 0 d sim)) :
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    let s1 := (sim.openSlot sender (alignList (cap κ) κ otId surv delta false j) d0).openSlot
      sender (alignList (cap κ) κ otId surv delta true j) d1
    let d' : SimSenderData :=
      { d with align0 := Function.update d.align0 j d0, align1 := Function.update d.align1 j d1 }
    let next := if j + 1 < majWidth κ then .openAlign d' (j + 1) else .verifyZ d' 0
    let tr' := { track sender otId with
      sAlign0 := Function.update (track sender otId).sAlign0 j d0
      sAlign1 := Function.update (track sender otId).sAlign1 j d1
      sOpenedAlign := j + 1 }
    GoodInv C cap otCap κ (s1.setSender sender otId next) ideal (track.set sender otId tr') := by
  intro surv delta s1 d' next tr'
  let sim' := s1.setSender sender otId next
  have hS0 := hInv.senderSlot sender hs otId hot
  obtain ⟨hj1, hjLt⟩ : 1 ≤ j ∧ j < majWidth κ := by simpa [hph] using hS0.idxBounds
  have hCoin : (track sender otId).sOpenedCoin = numPairs κ := by
    simpa [hph] using hS0.sOpenedCoinEq
  have hAl0 : (track sender otId).sOpenedAlign = j := by simpa [hph] using hS0.sOpenedAlignEq
  have hE0 : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  let l0 := alignList (cap κ) κ otId surv delta false j
  let l1 := alignList (cap κ) κ otId surv delta true j
  let op0 := (sim.simHCom.hcom.bank sender).opened
  let op1 := Function.update op0 l0 (some d0)
  let op' := Function.update op1 l1 (some d1)
  have hBankSelf : sim'.simHCom.hcom.bank sender =
      { sim.simHCom.hcom.bank sender with opened := op' } := by
    simp only [sim', s1, ComOTSimState.setSender, openSlot_bank_self, op', op1, op0, l0, l1]
  have hBankOther : ∀ q ≠ sender, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q :=
    fun q hq => by simp only [sim', s1, ComOTSimState.setSender, openSlot_bank_ne _ hq]
  have h0Lt : 0 < majWidth κ := Nat.zero_lt_succ (6 * κ)
  have hRng : ∀ br, ∀ x ∈ alignList (cap κ) κ otId surv delta br j,
      x < cap κ ∨ (otBase (cap κ) κ otId ≤ x ∧ x < otBase (cap κ) κ otId + 5 * numPairs κ) :=
    fun br x hx => by
      simp only [alignList, List.mem_append, blockASlots, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exact Or.inr (aSlot_in_senderWindow hjLt hk (surv j k) (delta j k ^^ br))
      · exact Or.inr (aSlot_in_senderWindow h0Lt hk (surv 0 k) (delta 0 k ^^ br))
  have hMemGe : ∀ br, ∃ x ∈ alignList (cap κ) κ otId surv delta br j, cap κ ≤ x := fun br =>
    ⟨aSlot (cap κ) κ otId j 0 (surv j 0) (delta j 0 ^^ br), by
      simp only [alignList, List.mem_append, blockASlots, List.mem_map, List.mem_range]
      exact Or.inl ⟨0, privRep_pos κ, rfl⟩,
     by have := (aSlot_in_senderWindow (c := cap κ) (otId := otId) hjLt (privRep_pos κ) (surv j 0)
          (delta j 0 ^^ br)).1
        unfold otBase at this
        omega⟩
  have hOpMeta : SenderOpenMeta (cap κ) κ otId op0 op' :=
    ((SenderOpenMeta.refl (cap κ) κ otId op0).step (hMemGe false) (hRng false)).step
      (hMemGe true) (hRng true)
  have hSurvEq : ∀ j' < majWidth κ, ∀ k < privRep κ, surv j' k = trSurv κ tr' j' k :=
    fun j' hj' k hk => by
      have hp := pairIdx_lt hj' hk
      dsimp only [surv, survSide, trSurv, tr']
      rw [hT0.1 _ (hCoin.symm ▸ hp), hT0.2.1 _ (by simp [hph, SimSenderPhase.stage, hp])]
  have hDeltaEq : ∀ j' < majWidth κ, ∀ k < privRep κ, delta j' k = tr'.sDelta (pairIdx κ j' k) :=
    fun j' hj' k hk => (hT0.2.2.1 _ (by simp [hph, SimSenderPhase.stage, pairIdx_lt hj' hk])).1
  have hNextProps : next ≠ .aborted ∧ senderRotLim κ next = numRots κ ∧
      senderCSLim κ next = numPairs κ ∧ next.data? = some d' ∧
      (6 ≤ next.stage ∧ next.stage ≤ 11) ∧ senderIdxOk (cap κ) κ next ∧ senderAlEq κ tr' next ∧
      (∀ p, senderDeltaCond κ p next → p < numPairs κ) ∧
      senderVerZLim κ next = 0 ∧ senderVerCircLim κ next = 0 := by
    dsimp only [next]
    split_ifs with hlt
    · exact ⟨by simp, rfl, rfl, rfl, by simp [SimSenderPhase.stage], ⟨by omega, hlt⟩, rfl,
        fun _ h => h.2, rfl, rfl⟩
    · have hEnd : j + 1 = majWidth κ := by omega
      exact ⟨by simp, rfl, rfl, rfl, by simp [SimSenderPhase.stage], h0Lt,
        by simp [senderAlEq, tr', hEnd], fun _ h => h.2, rfl, rfl⟩
  refine goodInv_sender_openStep hInv hs hot (next := next) (tr' := tr') (op' := op')
    (by simp [hph]) hNextProps.1 (by simp [ComOTSimState.setSender])
    (fun s' ot' hne => setSender_ne s1 sender s' otId ot' next hne)
    (by simpa [hph, senderRotLim] using hNextProps.2.1)
    (by simpa [hph, senderCSLim] using hNextProps.2.2.1)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hBankSelf hBankOther hOpMeta
    (fun _ _ _ => rfl) ⟨rfl, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
    (hInv.fotRel.of_sender_lateOpen hs (by simp [hph, senderRotLim]) (by simp [hph])
      (by simp [ComOTSimState.setSender]) hNextProps.2.1
      (fun s' ot' hne => setSender_ne s1 sender s' otId ot' next hne)
      ⟨rfl, rfl, rfl⟩ hBankOther ⟨rfl, rfl, rfl⟩) ?slot ?rtrack
  case slot =>
    have hAlignHit : ∀ surv' delta' br j' (hj2' : j' < majWidth κ) br1,
        alignList (cap κ) κ otId surv' delta' br j' =
          alignList (cap κ) κ otId surv delta br1 j →
        j' < tr'.sOpenedAlign ∧
        (∀ k < privRep κ, surv' 0 k = trSurv κ tr' 0 k ∧ surv' j' k = trSurv κ tr' j' k ∧
          (delta' 0 k ^^ br) = (tr'.sDelta (pairIdx κ 0 k) ^^ br1) ∧
          (delta' j' k ^^ br) = (tr'.sDelta (pairIdx κ j' k) ^^ br1)) :=
      fun surv' delta' br j' hj2' br1 hEq => by
        obtain ⟨_, rfl, hM⟩ := alignList_inj hj2' hjLt hEq
        refine ⟨by dsimp only [tr']; omega, fun k hk => ?_⟩
        have hm := hM k hk
        exact ⟨hm.1.trans (hSurvEq 0 h0Lt k hk), hm.2.1.trans (hSurvEq j' hjLt k hk),
          hm.2.2.1.trans (by rw [hDeltaEq 0 h0Lt k hk]),
          hm.2.2.2.trans (by rw [hDeltaEq j' hjLt k hk])⟩
    exact hS0.of_mid_step (d := d) (d' := d') (next := next) (tr' := tr')
      (by simp [hph, SimSenderPhase.data?]) (by simp [hph, SimSenderPhase.stage])
      (by simp [ComOTSimState.setSender]) hNextProps.2.2.2.1 hNextProps.2.2.2.2.1
      ⟨rfl, rfl, rfl, hBankOther (1 - sender) (show 1 - sender ≠ sender by omega),
        rfl, fun _ _ _ => rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl, by simp [d', show (0 : ℕ) ≠ j by omega, hT0.2.2.2.1],
        by simp [d', show (0 : ℕ) ≠ j by omega, hT0.2.2.2.2.1]⟩
      ⟨hCoin, hE0, rfl, rfl, by simp [tr', show (0 : ℕ) ≠ j by omega, hS0.sAlignZero.1],
        by simp [tr', show (0 : ℕ) ≠ j by omega, hS0.sAlignZero.2], rfl, rfl, rfl⟩
      (fun l hl => by
        rw [hBankSelf]
        have h1 : l ≠ l1 := fun h => alignList_length_ne_one (h ▸ hl)
        have h2 : l ≠ l0 := fun h => alignList_length_ne_one (h ▸ hl)
        dsimp only [op', op1, op0]
        update_simp)
      (fun surv0 delta0 br sl _ => by
        rw [hBankSelf]
        simp only [op', op1, op0, l0, l1, Function.update_of_ne alignList_ne_eOpenList.symm])
      hNextProps.2.2.2.2.2.1 hNextProps.2.2.2.2.2.2.1
      (fun p hp => hT0.2.2.1 p
        (by simp [hph, SimSenderPhase.stage, hNextProps.2.2.2.2.2.2.2.1 p hp]))
      (fun j' hj1' hj2' => by
        dsimp only [tr'] at hj2'
        by_cases hje : j' = j
        · subst hje
          simp [d', tr']
        · simpa only [d', tr', Function.update_of_ne hje] using
            hT0.2.2.2.2.2.2.2 j' hj1' (by omega))
      (fun _ _ p hp => (hT0.2.2.1 p (by simp [hph, SimSenderPhase.stage, hp])).2)
      (fun hC p hp _ => hS0.corruptRecvAudPassed hC p hp (by simp [hph, SimSenderPhase.stage]))
      (fun hC _ => hS0.corruptRecvNoFailAfterAudit hC (by simp [hph,
        SimSenderPhase.stage]) (by simp [hph]))
      (fun _ _ h => by simp [hNextProps.2.2.2.2.2.2.2.2.1] at h)
      (fun hC j' hj1' hj2' => by
        dsimp only [tr'] at hj2'
        have hBA : ∀ j0, simBlockABranch (cap κ) κ sender otId j0 d' sim' =
            simBlockABranch (cap κ) κ sender otId j0 d sim := fun j0 => by
          dsimp only [simBlockABranch, sim', s1, d']
          rw [hBankOther (1 - sender) (show 1 - sender ≠ sender by omega)]
          rfl
        rw [hBA j', hBA 0]
        by_cases hje : j' = j
        · subst hje
          simpa only [d', Function.update_self] using hCorAlign hC
        · simpa only [d', Function.update_of_ne hje] using
            hS0.corruptRecvAlignMatch hC d (by simp [hph, SimSenderPhase.data?]) j' hj1' (by omega))
      (fun _ _ _ h => by simp [hNextProps.2.2.2.2.2.2.2.2.2] at h)
      (fun hNC surv' delta' br j' hj1' hj2' v hv => by
        rw [hBankSelf] at hv
        dsimp only [op', op1, op0] at hv
        by_cases he1 : alignList (cap κ) κ otId surv' delta' br j' = l1
        · rw [he1, Function.update_self, Option.some.injEq] at hv
          obtain ⟨hLt, hM⟩ := hAlignHit surv' delta' br j' hj2' true he1
          exact ⟨hLt, true, hM, by
            rw [← hv, (alignList_inj hj2' hjLt he1).2.1]
            simp [tr']⟩
        · rw [Function.update_of_ne he1] at hv
          by_cases he0 : alignList (cap κ) κ otId surv' delta' br j' = l0
          · rw [he0, Function.update_self, Option.some.injEq] at hv
            obtain ⟨hLt, hM⟩ := hAlignHit surv' delta' br j' hj2' false he0
            exact ⟨hLt, false, hM, by
              rw [← hv, (alignList_inj hj2' hjLt he0).2.1]
              simp [tr']⟩
          · rw [Function.update_of_ne he0] at hv
            obtain ⟨hjLtOld, br0, hM, hvEq⟩ :=
              hS0.honestAlignOpenDom hNC surv' delta' br j' hj1' hj2' v hv
            refine ⟨by dsimp only [tr']; omega, br0, hM, ?_⟩
            cases br0 <;> simp [tr', Function.update_of_ne (show j' ≠ j by omega), hvEq])
  case rtrack =>
    intro hNC
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, fun _ _ => ⟨rfl, rfl⟩,
      fun _ => hE0, ⟨by simp [hph, SimSenderPhase.stage], by simp [hph, SimSenderPhase.data?]⟩,
      fun surv' delta' br j' hj1' hj2' v hv => ?_⟩
    have hjOld := (hS0.honestAlignOpenDom hNC surv' delta' br j' hj1' hj2' v hv).1
    have hne : ∀ br1, alignList (cap κ) κ otId surv' delta' br j' ≠
        alignList (cap κ) κ otId surv delta br1 j := fun br1 hEq => by
      have := (alignList_inj hj2' hjLt hEq).2.1
      omega
    simpa only [op', op1, op0, l0, l1, Function.update_of_ne (hne true),
      Function.update_of_ne (hne false)] using hv

private theorem goodInv_sender_verify_advance {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {next : SimSenderPhase}
    (hData0 : (sim.simSender sender otId).data? = some d)
    (hStage0 : 9 ≤ (sim.simSender sender otId).stage ∧ (sim.simSender sender otId).stage ≤ 10)
    (hNeAb : sim.simSender sender otId ≠ .aborted)
    (hNextData : next.data? = some d) (hNextStage : 9 ≤ next.stage ∧ next.stage ≤ 11)
    (hNextNeAb : next ≠ .aborted)
    (hIdx : senderIdxOk (cap κ) κ next)
    (hVerZ : (1 - sender) ∈ C → ∀ j', j' < senderVerZLim κ next →
      ((sim.simHCom.hcom.bank (1 - sender)).bits (zSlot (cap κ) κ otId j')).isSome = true ∧
      (sim.simHCom.hcom.bank (1 - sender)).opened
        (zCheckList (cap κ) κ otId (survSide κ d.cSBits d.cRBits j') j' (d.align0 j') (d.align1 j'))
        = some (d.align0 j'))
    (hVerCirc : (1 - sender) ∈ C → ∀ g' (hg' : g' < (majCircuit κ).gates.length),
      g' < senderVerCircLim κ next →
      ((sim.simHCom.hcom.bank (1 - sender)).bits
        (majWireSlot (cap κ) κ otId ((majCircuit κ).gates[g']'hg').dst)).isSome = true ∧
      match (majCircuit κ).gates[g']'hg' with
      | .xor dst srcs const =>
        (sim.simHCom.hcom.bank (1 - sender)).opened (circXorList (cap κ) κ otId dst srcs) =
          some const
      | .and dst a b =>
        sim.simHCom.andSlots (1 - sender) (majWireSlot (cap κ) κ otId dst) =
          .verified (majWireSlot (cap κ) κ otId a) (majWireSlot (cap κ) κ otId b)) :
    GoodInv C cap otCap κ (sim.setSender sender otId next) ideal track := by
  have hS0 := hInv.senderSlot sender hs otId hot
  have hCoin : (track sender otId).sOpenedCoin = numPairs κ := by
    have := hS0.sOpenedCoinEq
    cases hph : sim.simSender sender otId <;>
      simp only [hph, SimSenderPhase.stage] at hStage0 this <;> omega
  have hAl : (track sender otId).sOpenedAlign = majWidth κ := by
    have := hS0.sOpenedAlignEq
    cases hph : sim.simSender sender otId <;>
      simp only [hph, SimSenderPhase.stage] at hStage0 this <;> omega
  have hE0 : (track sender otId).sOpenedE = false := by
    have := hS0.sOpenedEEq
    cases hph : sim.simSender sender otId <;>
      simp only [hph, SimSenderPhase.stage] at hStage0 this <;> omega
  have hT0 := hS0.trackDataMatch d hData0
  have hRot : senderRotLim κ next = senderRotLim κ (sim.simSender sender otId) := by
    cases h1 : sim.simSender sender otId <;> simp only [h1, SimSenderPhase.stage] at hStage0
    all_goals first | omega | (cases next <;> simp only [SimSenderPhase.stage] at hNextStage <;>
      first | omega | rfl)
  have hCoinLim : senderCSLim κ next = senderCSLim κ (sim.simSender sender otId) := by
    cases h1 : sim.simSender sender otId <;> simp only [h1, SimSenderPhase.stage] at hStage0
    all_goals first | omega | (cases next <;> simp only [SimSenderPhase.stage] at hNextStage <;>
      first | omega | rfl)
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_sender_purePhase hInv hs hot next (track sender otId) hNeAb hNextNeAb hRot
    hCoinLim rfl (fun _ _ => ⟨rfl, rfl⟩) ?_
    (fun hr => (hInv.recvSlot sender hr otId hot).of_sender_latePhase hs
      ⟨by omega, by simp [hData0]⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact hS0.of_mid_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    hData0 ⟨by omega, by omega⟩ (by simp [ComOTSimState.setSender]) hNextData
    ⟨by omega, by omega⟩ ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, hT0.2.2.2.1, hT0.2.2.2.2.1⟩
    ⟨hCoin, hE0, rfl, rfl, hS0.sAlignZero.1, hS0.sAlignZero.2, rfl, rfl, rfl⟩
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) hIdx
    (by cases next <;> simp only [SimSenderPhase.stage] at hNextStage <;> first | omega | exact hAl)
    (fun p hp => hT0.2.2.1 p (by
      have hlt : p < numPairs κ := by
        cases next <;> simp only [SimSenderPhase.stage] at hNextStage <;> first | omega | exact hp.2
      cases h : sim.simSender sender otId <;>
        simp only [h, SimSenderPhase.stage] at hStage0 ⊢ <;> omega))
    hT0.2.2.2.2.2.2.2
    (fun hC h => hS0.corruptRecvDeltaOpened hC (Or.inl h))
    (fun hC p hp _ => hS0.corruptRecvAudPassed hC p hp (by
      cases h : sim.simSender sender otId <;>
        simp only [h, SimSenderPhase.stage] at hStage0 ⊢ <;>
        first | omega | exact ⟨by omega, by simp⟩))
    (fun hC _ => hS0.corruptRecvNoFailAfterAudit hC (by omega) hNeAb)
    hVerZ (fun hC j' hj1' hj2' => hS0.corruptRecvAlignMatch hC d hData0 j' hj1' hj2')
    hVerCirc hS0.honestAlignOpenDom

private theorem goodInv_senderStep_verifyZ {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {j : ℕ}
    (hph : sim.simSender sender otId = .verifyZ d j)
    (hZDel : (sim.simHCom.hcom.bank (1 - sender)).comDelivered (zSlot (cap κ) κ otId j) = true)
    (hZOp : (sim.simHCom.hcom.bank (1 - sender)).opened
      (zCheckList (cap κ) κ otId (survSide κ d.cSBits d.cRBits j) j (d.align0 j) (d.align1 j)) =
      some (d.align0 j)) :
    let next := if j + 1 < majWidth κ then .verifyZ d (j + 1) else .verifyCirc d 0
    GoodInv C cap otCap κ (sim.setSender sender otId next) ideal track := by
  intro next
  have hS0 := hInv.senderSlot sender hs otId hot
  have hjLt : j < majWidth κ := by simpa [hph] using hS0.idxBounds
  refine goodInv_sender_verify_advance (d := d) (next := next) hInv hs hot
    (by simp [hph, SimSenderPhase.data?])
    (by simp [hph, SimSenderPhase.stage]) (by simp [hph])
    (by dsimp only [next]; split_ifs <;> rfl)
    (by dsimp only [next]; split_ifs <;> simp [SimSenderPhase.stage])
    (by dsimp only [next]; split_ifs <;> simp)
    (by dsimp only [next]; split_ifs with hlt <;> simp [senderIdxOk, hlt, majCircuit_gates_pos κ])
    (fun hC j' hj' => by
      have hjLim : j' < j + 1 := by
        dsimp only [next] at hj'
        split_ifs at hj' <;> simp only [senderVerZLim] at hj' <;> omega
      by_cases hje : j' = j
      · subst hje
        exact ⟨(hInv.bankRel (1 - sender)).comDelBits _ hZDel, hZOp⟩
      · exact hS0.corruptRecvVerZ hC d (by simp [hph, SimSenderPhase.data?]) j'
          (by simp [hph, senderVerZLim, show j' < j by omega]))
    (fun _ _ _ h => by
      dsimp only [next] at h
      split_ifs at h <;> simp [senderVerCircLim] at h)

private theorem goodInv_senderStep_verifyCirc {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {g : ℕ}
    (hph : sim.simSender sender otId = .verifyCirc d g)
    (hg : g < (majCircuit κ).gates.length)
    (hDstDel : (sim.simHCom.hcom.bank (1 - sender)).comDelivered
      (majWireSlot (cap κ) κ otId ((majCircuit κ).gates[g]'hg).dst) = true)
    (hGate : match (majCircuit κ).gates[g]'hg with
      | .xor dst srcs const =>
        (sim.simHCom.hcom.bank (1 - sender)).opened (circXorList (cap κ) κ otId dst srcs) =
          some const
      | .and dst a b =>
        sim.simHCom.andSlots (1 - sender) (majWireSlot (cap κ) κ otId dst) =
          .verified (majWireSlot (cap κ) κ otId a) (majWireSlot (cap κ) κ otId b)) :
    let next := if g + 1 < (majCircuit κ).gates.length then .verifyCirc d (g + 1) else .waitD d
    GoodInv C cap otCap κ (sim.setSender sender otId next) ideal track := by
  intro next
  have hS0 := hInv.senderSlot sender hs otId hot
  refine goodInv_sender_verify_advance (d := d) (next := next) hInv hs hot
    (by simp [hph, SimSenderPhase.data?])
    (by simp [hph, SimSenderPhase.stage]) (by simp [hph])
    (by dsimp only [next]; split_ifs <;> rfl)
    (by dsimp only [next]; split_ifs <;> simp [SimSenderPhase.stage])
    (by dsimp only [next]; split_ifs <;> simp)
    (by dsimp only [next]; split_ifs with hlt <;> simp [senderIdxOk, hlt])
    (fun hC j' hj' => hS0.corruptRecvVerZ hC d (by simp [hph, SimSenderPhase.data?]) j' (by
      have hjW : j' < majWidth κ := by
        dsimp only [next] at hj'
        split_ifs at hj' <;> simpa [senderVerZLim] using hj'
      simp [hph, senderVerZLim, hjW]))
    (fun hC g' hg' hgl => by
      have hgLim : g' < g + 1 := by
        dsimp only [next] at hgl
        split_ifs at hgl with hlt <;> simp [senderVerCircLim] at hgl <;> omega
      by_cases hge : g' = g
      · subst hge
        exact ⟨(hInv.bankRel (1 - sender)).comDelBits _ hDstDel, hGate⟩
      · exact hS0.corruptRecvVerCirc hC d (by simp [hph, SimSenderPhase.data?]) g' hg'
          (by simp [hph, senderVerCircLim, show g' < g by omega]))

/-! ### Sender terminal phase `waitFinal` and outer `deliverD` -/

private theorem goodInv_senderStep_waitFinal {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {slotC : ℕ} {e0 e1 : Bool}
    (hph : sim.simSender sender otId = .waitFinal d slotC e0 e1)
    (hOutDel : (sim.simHCom.hcom.bank (1 - sender)).comDelivered d.slotOut = true)
    (hFinOp : (sim.simHCom.hcom.bank (1 - sender)).opened
      (finalCheckList (cap κ) κ otId d.slotOut slotC e0 e1) = some e0) :
    GoodInv C cap otCap κ (sim.setSender sender otId (.done slotC d.slotOut))
      (ideal.stepBackdoor (.deliverSendOT sender otId)).2 track := by
  let ideal' := (ideal.stepBackdoor (.deliverSendOT sender otId)).2
  have hS0 := hInv.senderSlot sender hs otId hot
  have hSub := hS0.dataSub d (by simp [hph, SimSenderPhase.data?])
  have hOutLt : d.slotOut < cap κ := (hS0.idealSubValid _ hSub).2.2.1
  have hAbF := hS0.notAborted_of_ne_aborted (by simp [hph])
  obtain ⟨_, _, _, hCor, hHon⟩ := hS0.waitFinalMatch d slotC e0 e1 hph
  have hReady : (ideal.otSlots sender otId).recvSub = some ⟨slotC, d.slotOut⟩ ∧
      (ideal.otSlots sender otId).recvDelivered = true ∧
      ∃ z, (ideal.otSlots sender otId).outputBit = some z ∧
        (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut = some z :=
    if hC : (1 - sender) ∈ C then
      let ⟨hrSub, hrDel, _⟩ := hCor hC
      ⟨hrSub, hrDel, sender_waitFinal_sound hInv hs hC hot hph hFinOp⟩
    else
      let ⟨hrSub, hFin⟩ := hHon hC
      ⟨hrSub, hFin hFinOp⟩
  obtain ⟨hrSub, hrDel, z, hzOut, hzBits⟩ := hReady
  have hIdComDel : (ideal.hcomAnd.hcom.bank (1 - sender)).comDelivered d.slotOut = true :=
    (hInv.bankRel (1 - sender)).comDelUser d.slotOut hOutLt ▸ hOutDel
  obtain ⟨hOTSelf, hOTNe, hHCom, hCapEq⟩ :
      ideal'.otSlots sender otId = { ideal.otSlots sender otId with senderDelivered := true } ∧
      (∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → ideal'.otSlots s1 ot1 = ideal.otSlots s1 ot1) ∧
      ideal'.hcomAnd = ideal.hcomAnd ∧ ideal'.otCap = otCap κ :=
    ⟨by simp [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hot, hAbF, hrDel, hSub, hrSub, hzOut,
        hzBits, hIdComDel, ComOTState.setOT],
     fun s1 ot1 hne => by
      simp only [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hot, hAbF, hrDel, hSub, hrSub,
        hzOut, hzBits, hIdComDel, Bool.not_false, Bool.and_self, decide_true, ↓reduceIte]
      exact setOT_ne ideal sender s1 otId ot1 _ hne,
     by simp [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hot, hAbF, hrDel, hSub, hrSub, hzOut,
        hzBits, hIdComDel, ComOTState.setOT],
     by simp [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hot, hAbF, hrDel, hSub, hrSub, hzOut,
        hzBits, hIdComDel, ComOTState.setOT]⟩
  dsimp only [ideal'] at hOTSelf hOTNe hHCom hCapEq
  have hCoin : (track sender otId).sOpenedCoin = numPairs κ := by
    simpa [hph] using hS0.sOpenedCoinEq
  have hAl : (track sender otId).sOpenedAlign = majWidth κ := by
    simpa [hph] using hS0.sOpenedAlignEq
  have hET : (track sender otId).sOpenedE = true := by simpa [hph] using hS0.sOpenedEEq
  refine
    { otCapEq := hCapEq
      bankRel := fun q => by
        by_cases hqs : q = sender
        · subst hqs
          have hb := (hInv.bankRel q).congr rfl (by rw [hHCom]) rfl (by rw [hHCom]) rfl rfl
          exact { hb with
            honestScratchBits := fun hqC x hge hlt exp hexp => by
              by_cases hotEq : slotOTId (cap κ) κ x = otId
              · rw [hotEq] at hexp
                have hOcc : scratchOcc κ (.done slotC d.slotOut) (sim.simRecv (1 - q) otId)
                    (slotOff (cap κ) κ x) =
                    scratchOcc κ (sim.simSender q otId) (sim.simRecv (1 - q) otId)
                      (slotOff (cap κ) κ x) := by
                  rw [hph]
                  unfold scratchOcc
                  split_ifs <;> rfl
                simp only [ComOTSimState.setSender, Function.update_self, hOcc] at hexp
                exact (hInv.bankRel q).honestScratchBits hqC x hge hlt exp (hotEq ▸ hexp)
              · rw [setSender_ne sim q q otId _ (.done slotC d.slotOut) (Or.inr hotEq)] at hexp
                exact (hInv.bankRel q).honestScratchBits hqC x hge hlt exp hexp }
        · exact (hInv.bankRel q).congr rfl (by rw [hHCom]) rfl (by rw [hHCom])
            (funext fun _ =>
              setSender_ne sim sender q otId _ (.done slotC d.slotOut) (Or.inl hqs)) rfl
      fotRel := MidTrack.set_self_eq track sender otId ▸
        hInv.fotRel.of_sender_lateOpen (next := .done slotC d.slotOut) hs
          (by simp [hph, senderRotLim]) (by simp [hph])
          (by simp [ComOTSimState.setSender]) rfl
          (fun s' ot' hne => setSender_ne sim sender s' otId ot' _ hne)
          ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) ⟨rfl, rfl, rfl⟩
      senderSlot := fun s1 hs1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact { hS0 with
            annMatch := fun sub h => by simpa only [hOTSelf, hHCom] using hS0.annMatch sub h
            idealSubValid := fun sub h => by
              simpa only [hHCom] using hS0.idealSubValid sub (by simpa only [hOTSelf] using h)
            idleIff := by simp [ComOTSimState.setSender, hS0.annSome_of_ne_idle (by simp [hph])]
            dataSub := fun _ h => by simp [ComOTSimState.setSender, SimSenderPhase.data?] at h
            doneIff := fun sc sl => by
              simp only [ComOTSimState.setSender, Function.update_self, hOTSelf, hSub, hrSub,
                Option.some.injEq, exists_eq_left', true_and]
              exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩
            delHasSub := fun _ => by simp [hOTSelf, hSub, hrSub]
            abortedIff := by simp [ComOTSimState.setSender, hOTSelf, hAbF]
            notBothDoneAborted := fun _ => by simpa only [hOTSelf] using hAbF
            idxBounds := by simp [ComOTSimState.setSender]
            sOpenedCoinEq := by simp [ComOTSimState.setSender, hCoin]
            sOpenedAlignEq := by simp [ComOTSimState.setSender, hAl]
            sOpenedEEq := by simp [ComOTSimState.setSender, hET]
            trackDataMatch := fun _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.data?] at h
            waitFinalMatch := fun _ _ _ _ h => by simp [ComOTSimState.setSender] at h
            afterWaitRecvRot := fun hC j hj k hk side _ =>
              hS0.afterWaitRecvRot hC j hj k hk side (Or.inl (by simp [hph, SimSenderPhase.stage]))
            corruptRecvAudPassed := fun hC p hp _ =>
              hS0.corruptRecvAudPassed hC p hp (by simp [hph, SimSenderPhase.stage])
            corruptRecvNoFailAfterAudit := fun hC _ _ =>
              hS0.corruptRecvNoFailAfterAudit hC (by simp [hph,
                SimSenderPhase.stage]) (by simp [hph])
            corruptRecvVerZ := fun _ _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.data?] at h
            corruptRecvAlignMatch := fun _ _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.data?] at h
            corruptRecvVerCirc := fun _ _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.data?] at h
            corruptRecvNoEarlySub := fun _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.stage] at h
            honestCRSync := fun hNC p hp _ =>
              hS0.honestCRSync hNC p hp (by simp [hph, SimSenderPhase.stage])
            noEarlyEOpen := fun _ _ _ _ _ h => by
              simp [ComOTSimState.setSender, SimSenderPhase.stage] at h
            honestEOpened := fun _ _ _ _ h => by simp [ComOTSimState.setSender] at h
            honestEOpenDom := fun hNC s0 d0 br sl hsl v hv => by
              simpa only [hOTSelf] using hS0.honestEOpenDom hNC s0 d0 br sl hsl v hv }
        · exact (hInv.senderSlot s1 hs1 ot1 hot1).of_bank_monotone
            (setSender_ne sim sender s1 otId ot1 (.done slotC d.slotOut) (not_and_or.mp hEq))
            rfl rfl rfl (fun _ _ _ => rfl) (hOTNe _ _ (not_and_or.mp hEq)) rfl
            (fun _ _ => by rw [hHCom]) (fun _ _ => by rw [hHCom]) (fun _ _ => rfl)
            (fun _ _ _ _ ho => ho) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs1 hC hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          have hR0 := hInv.recvSlot s1 hr1 ot1 hot1
          exact { hR0 with
            annMatch := fun sub h => by simpa only [hOTSelf, hHCom] using hR0.annMatch sub h
            idealSubValid := fun sub h => by
              simpa only [hHCom] using hR0.idealSubValid sub (by simpa only [hOTSelf] using h)
            dataSub := fun dR h => by simpa only [hOTSelf] using hR0.dataSub dR h
            doneIff := fun a b sl => by
              simpa only [ComOTSimState.setSender, hOTSelf] using hR0.doneIff a b sl
            doneHasOut := fun a b sl h => by simpa only [hOTSelf] using hR0.doneHasOut a b sl h
            delHasSub := by simpa only [hOTSelf] using hR0.delHasSub
            abortedIff := by simpa only [ComOTSimState.setSender, hOTSelf] using hR0.abortedIff
            notBothDoneAborted := by simpa only [hOTSelf] using hR0.notBothDoneAborted
            corruptSenderNoEarlySub := fun hC => absurd hC hs
            honestPairSync := fun hNC dR hdR pIdx hpIdx =>
              ⟨(hR0.honestPairSync hNC dR hdR pIdx hpIdx).1,
               (hR0.honestPairSync hNC dR hdR pIdx hpIdx).2.1,
               fun _ h => by simp [ComOTSimState.setSender, SimSenderPhase.data?] at h⟩ }
        · exact (hInv.recvSlot s1 hr1 ot1 hot1).of_bank_monotone rfl rfl
            (setSender_ne sim sender s1 otId ot1 (.done slotC d.slotOut) (not_and_or.mp hEq)) rfl
            (fun _ _ _ _ => rfl) (hOTNe _ _ (not_and_or.mp hEq)) rfl (fun _ _ => by rw [hHCom])
            (fun _ _ => rfl) (fun _ _ _ ho => ho) (fun _ _ => rfl) (fun _ _ hy => hy)
      corruptSenderIdle := fun s1 hC ot1 => by
        simpa only [ComOTSimState.setSender,
          Function.update_of_ne (show s1 ≠ sender from fun h => hs (h ▸ hC))] using
          hInv.corruptSenderIdle s1 hC ot1
      corruptRecvIdle := hInv.corruptRecvIdle
      outOfRangeIdle := fun s1 ot1 hge => by
        simpa only [ComOTSimState.setSender,
          show (Function.update sim.simSender sender
            (Function.update (sim.simSender sender) otId (.done slotC d.slotOut))) s1 ot1 =
            sim.simSender s1 ot1 from setSender_ne sim sender s1 otId ot1 _ (Or.inr (by omega)),
          hOTNe s1 ot1 (Or.inr (by omega))] using hInv.outOfRangeIdle s1 ot1 hge }

private theorem goodInv_deliverD_step {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId slotC : ℕ} (hot : otId < otCap κ) (hslotC : slotC < cap κ)
    {d : SimSenderData} {dBit e0 e1 : Bool}
    (hph : sim.simSender sender otId = .waitD d)
    (hAuth : (1 - sender) ∉ C → sim.simRecvAnn sender otId = some ⟨slotC, d.slotOut⟩)
    (hCDel : (sim.simHCom.hcom.bank (1 - sender)).comDelivered slotC = true)
    (hDOp : (sim.simHCom.hcom.bank (1 - sender)).opened (dOpenList (cap κ) κ otId slotC) =
      some dBit)
    (hId : ideal'.otCap = ideal.otCap ∧ ideal'.hcomAnd = ideal.hcomAnd ∧
      (∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → ideal'.otSlots s1 ot1 = ideal.otSlots s1 ot1) ∧
      ((1 - sender) ∉ C → ideal'.otSlots sender otId = ideal.otSlots sender otId) ∧
      ((1 - sender) ∈ C →
        (ideal'.otSlots sender otId).senderSub = (ideal.otSlots sender otId).senderSub ∧
        (ideal'.otSlots sender otId).senderDelivered = (ideal.otSlots sender otId).senderDelivered ∧
        (ideal'.otSlots sender otId).senderAborted = (ideal.otSlots sender otId).senderAborted ∧
        (ideal'.otSlots sender otId).recvSub = some ⟨slotC, d.slotOut⟩ ∧
        (ideal'.otSlots sender otId).recvDelivered = true ∧
        ∃ z, (ideal'.otSlots sender otId).outputBit = some z ∧
          let cBit := ((sim.simHCom.hcom.bank (1 - sender)).bits slotC).getD false
          (if cBit then e1 else e0) = (simBlockABranch (cap κ) κ sender otId 0 d sim ^^ z))) :
    let surv0 := survSide κ d.cSBits d.cRBits 0
    let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
    let s1 := (sim.openSlot sender (eOpenList (cap κ) κ otId surv0 delta0 dBit d.slot0) e0).openSlot
      sender (eOpenList (cap κ) κ otId surv0 delta0 (!dBit) d.slot1) e1
    let tr' := { track sender otId with sOpenedE := true, sDBit := dBit, sE0 := e0, sE1 := e1 }
    GoodInv C cap otCap κ (s1.setSender sender otId (.waitFinal d slotC e0 e1)) ideal'
      (track.set sender otId tr') := by
  intro surv0 delta0 s1 tr'
  let sim' := s1.setSender sender otId (.waitFinal d slotC e0 e1)
  have hS0 := hInv.senderSlot sender hs otId hot
  have hSub := hS0.dataSub d (by simp [hph, SimSenderPhase.data?])
  have hSubVal := hS0.idealSubValid _ hSub
  have hCoin : (track sender otId).sOpenedCoin = numPairs κ := by
    simpa [hph] using hS0.sOpenedCoinEq
  have hAl : (track sender otId).sOpenedAlign = majWidth κ := by
    simpa [hph] using hS0.sOpenedAlignEq
  have hE0 : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  let l0 := eOpenList (cap κ) κ otId surv0 delta0 dBit d.slot0
  let l1 := eOpenList (cap κ) κ otId surv0 delta0 (!dBit) d.slot1
  let op0 := (sim.simHCom.hcom.bank sender).opened
  let op1 := Function.update op0 l0 (some e0)
  let op' := Function.update op1 l1 (some e1)
  have hBankSelf : sim'.simHCom.hcom.bank sender =
      { sim.simHCom.hcom.bank sender with opened := op' } := by
    simp only [sim', s1, ComOTSimState.setSender, openSlot_bank_self, op', op1, op0, l0, l1]
  have hBankOther : ∀ q ≠ sender, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q :=
    fun q hq => by simp only [sim', s1, ComOTSimState.setSender, openSlot_bank_ne _ hq]
  have hRB := hBankOther (1 - sender) (show 1 - sender ≠ sender by omega)
  have h0Lt : 0 < majWidth κ := Nat.zero_lt_succ (6 * κ)
  have hRng : ∀ br sl, sl < cap κ → ∀ x ∈ eOpenList (cap κ) κ otId surv0 delta0 br sl,
      x < cap κ ∨ (otBase (cap κ) κ otId ≤ x ∧ x < otBase (cap κ) κ otId + 5 * numPairs κ) :=
    fun br sl hsl x hx => by
      simp only [eOpenList, List.mem_append, blockASlots, List.mem_map, List.mem_range,
        List.mem_singleton] at hx
      rcases hx with ⟨k, hk, rfl⟩ | rfl
      · exact Or.inr (aSlot_in_senderWindow h0Lt hk (surv0 k) (delta0 k ^^ br))
      · exact Or.inl hsl
  have hMemGe : ∀ br sl, ∃ x ∈ eOpenList (cap κ) κ otId surv0 delta0 br sl, cap κ ≤ x :=
    fun br sl => ⟨aSlot (cap κ) κ otId 0 0 (surv0 0) (delta0 0 ^^ br), by
      simp only [eOpenList, List.mem_append, blockASlots, List.mem_map, List.mem_range]
      exact Or.inl ⟨0, privRep_pos κ, rfl⟩,
     by have := (aSlot_in_senderWindow (c := cap κ) (otId := otId) h0Lt (privRep_pos κ) (surv0 0)
          (delta0 0 ^^ br)).1
        unfold otBase at this
        omega⟩
  have hOpMeta : SenderOpenMeta (cap κ) κ otId op0 op' :=
    ((SenderOpenMeta.refl (cap κ) κ otId op0).step (hMemGe dBit d.slot0)
      (hRng dBit d.slot0 hSubVal.1)).step (hMemGe (!dBit) d.slot1)
      (hRng (!dBit) d.slot1 hSubVal.2.1)
  refine goodInv_sender_openStep hInv hs hot (next := .waitFinal d slotC e0 e1) (tr' := tr')
    (op' := op') (by simp [hph]) (by simp) (by simp [ComOTSimState.setSender])
    (fun s' ot' hne => setSender_ne s1 sender s' otId ot' _ hne)
    (by simp [hph, senderRotLim]) (by simp [hph, senderCSLim])
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hBankSelf hBankOther hOpMeta
    (fun _ _ _ => rfl) ⟨hId.1, hId.2.1, hId.2.2.1, hId.2.2.2.1⟩
    (hInv.fotRel.of_sender_lateOpen (next := .waitFinal d slotC e0 e1) hs
      (by simp [hph, senderRotLim]) (by simp [hph]) (by simp [ComOTSimState.setSender]) rfl
      (fun s' ot' hne => setSender_ne s1 sender s' otId ot' _ hne)
      ⟨rfl, rfl, rfl⟩ hBankOther ⟨rfl, rfl, rfl⟩) ?slot ?rtrack
  case slot =>
    have hIdS : (ideal'.otSlots sender otId).senderSub = (ideal.otSlots sender otId).senderSub ∧
        (ideal'.otSlots sender otId).senderDelivered = (ideal.otSlots sender otId).senderDelivered ∧
        (ideal'.otSlots sender otId).senderAborted = (ideal.otSlots sender otId).senderAborted := by
      by_cases hC : (1 - sender) ∈ C
      · obtain ⟨a, b, c, _⟩ := hId.2.2.2.2 hC
        exact ⟨a, b, c⟩
      · simp [hId.2.2.2.1 hC]
    have hOpLen1 : ∀ l : List ℕ, l.length = 1 → op' l = op0 l := fun l hl => by
      have h1 : l ≠ l1 := fun h => eOpenList_length_ne_one (h ▸ hl)
      have h2 : l ≠ l0 := fun h => eOpenList_length_ne_one (h ▸ hl)
      simp only [op', op1, op0, Function.update_of_ne h1, Function.update_of_ne h2]
    have hBA : ∀ j0, simBlockABranch (cap κ) κ sender otId j0 d sim' =
        simBlockABranch (cap κ) κ sender otId j0 d sim := fun j0 => by
      dsimp only [simBlockABranch, sim', s1]
      rw [hRB]
      rfl
    have hS0Eq : ∀ k < privRep κ, surv0 k = trSurv κ tr' 0 k ∧
        delta0 k = tr'.sDelta (pairIdx κ 0 k) := fun k hk => by
      have hp := pairIdx_lt h0Lt hk
      exact ⟨by dsimp only [surv0, survSide, trSurv, tr']
                rw [hT0.1 _ (hCoin.symm ▸ hp), hT0.2.1 _ (by simp [hph, SimSenderPhase.stage, hp])],
        (hT0.2.2.1 _ (by simp [hph, SimSenderPhase.stage, hp])).1⟩
    refine hS0.of_step (sim' := sim') (d := d) (d' := d) (next := .waitFinal d slotC e0 e1)
      (tr' := tr') (by simp [hph, SimSenderPhase.data?]) (by simp [hph, SimSenderPhase.stage])
      (by simp [sim', ComOTSimState.setSender]) rfl (by simp [SimSenderPhase.stage])
      ⟨rfl, rfl, hRB⟩ ⟨hId.2.1, hIdS.1, hIdS.2.1, hIdS.2.2⟩ ⟨rfl, rfl, rfl⟩ rfl
      hslotC hCoin hAl rfl hS0.sAlignZero
      ⟨hT0.1, fun p hp => hT0.2.1 p (by simp [hph, SimSenderPhase.stage, hp]),
       fun p hp => hT0.2.2.1 p (by simp [hph, SimSenderPhase.stage, hp.2]),
       hT0.2.2.2.1, hT0.2.2.2.2.1, hT0.2.2.2.2.2.2.2⟩
      (fun d1 sc e0' e1' h => by
        rcases SimSenderPhase.waitFinal.inj h with ⟨rfl, rfl, rfl, rfl⟩
        dsimp only
        rw [hRB]
        refine ⟨rfl, rfl, hDOp, fun hC => ?_, fun hNC => ?_⟩
        · obtain ⟨_, _, _, hrSub, hrDel, z, hzOut, hec⟩ := hId.2.2.2.2 hC
          exact ⟨hrSub, hrDel, z, hzOut, (hInv.bankRel (1 - sender)).comDelBits _ hCDel,
            (hBA 0).symm ▸ hec⟩
        · have hR0 := hInv.recvSlot sender hNC otId hot
          refine ⟨hId.2.2.2.1 hNC ▸ (hR0.annMatch _ (hAuth hNC)).1, fun hFin => ?_⟩
          exact nomatch (hR0.noEarlyFinalOpen d.slotOut slotC e0 e1 hSubVal.2.2.1
            (Or.inr ⟨hs, hE0⟩) ▸ hFin))
      hS0.noEscapeRecv
      (fun hC hF => by
        dsimp only
        rw [hRB]
        exact hS0.rFailedAnyWitness hC hF)
      (fun _ _ p hp => hRB.symm ▸ (hT0.2.2.1 p (by simp [hph, SimSenderPhase.stage, hp])).2)
      (fun hC j hj k hk => by
        obtain ⟨a, b, c⟩ := hS0.pivotValid hC j hj k hk
        exact ⟨a, b, by
          simpa only [recvSideSafe, trSurv, tr', hRB, show sim'.simFOT = sim.simFOT from rfl] using
            c⟩)
      (fun hC p hp => by
        dsimp only
        rw [hRB]
        exact hS0.corruptRecvCoinOpenTrack hC p hp)
      (fun hC p hp _ => hRB.symm ▸ hS0.corruptRecvAudPassed hC p hp
        (by simp [hph, SimSenderPhase.stage]))
      (fun hC _ => hS0.corruptRecvNoFailAfterAudit hC (by simp [hph,
        SimSenderPhase.stage]) (by simp [hph]))
      (fun hC j hj => by
        dsimp only
        rw [hRB]
        exact hS0.corruptRecvVerZ hC d (by simp [hph, SimSenderPhase.data?]) j
          (by simpa [hph, senderVerZLim] using hj))
      (fun hC j hj1 hj2 => by
        rw [hRB, hBA j, hBA 0]
        exact hS0.corruptRecvAlignMatch hC d (by simp [hph, SimSenderPhase.data?]) j hj1 hj2)
      (fun hC g hg hgl => by
        dsimp only
        rw [hRB]
        exact hS0.corruptRecvVerCirc hC d (by simp [hph, SimSenderPhase.data?]) g hg
          (by simpa [hph, senderVerCircLim] using hgl))
      (fun _ h => by simp [SimSenderPhase.stage] at h)
      (fun hNC p hp => by
        rw [hBankSelf]
        obtain ⟨h1, ⟨a0, h2a, h2b⟩, ⟨a1, h3a, h3b⟩⟩ := hS0.honestAudOpened hNC p hp
        exact ⟨(hOpLen1 _ rfl).trans h1, ⟨a0, h2a, (hOpLen1 _ rfl).trans h2b⟩,
          ⟨a1, h3a, (hOpLen1 _ rfl).trans h3b⟩⟩)
      (fun p hp v hv => by
        rw [hBankSelf] at hv
        exact hS0.honestCSOpenDom p hp v ((hOpLen1 _ rfl).symm.trans hv))
      (fun _ _ _ _ _ h => by simp [SimSenderPhase.stage] at h)
      (fun d1 sc e0' e1' h => by
        rcases SimSenderPhase.waitFinal.inj h with ⟨rfl, rfl, rfl, rfl⟩
        rw [hBankSelf]
        dsimp only
        have h01 : l0 ≠ l1 := eOpenList_ne_branch (cap κ) κ otId d.slot0 d.slot1 surv0 delta0 dBit
        exact ⟨by
            change op' l0 = some e0
            simp only [op', op1, Function.update_of_ne h01, Function.update_self],
          by
            change op' l1 = some e1
            simp only [op', Function.update_self]⟩)
      (fun hNC sA dA br j' hj1' hj2' v hv => by
        rw [hBankSelf] at hv
        simp only [op', op1, op0, l0, l1, Function.update_of_ne alignList_ne_eOpenList] at hv
        exact hS0.honestAlignOpenDom hNC sA dA br j' hj1' hj2' v hv)
      (fun hNC s0' d0' br sl hsl v hv => by
        rw [hBankSelf] at hv
        rw [hIdS.1]
        dsimp only [op', op1, op0] at hv
        by_cases he1 : eOpenList (cap κ) κ otId s0' d0' br sl = l1
        · rw [he1, Function.update_self, Option.some.injEq] at hv
          obtain ⟨_, rfl, hM⟩ := eOpenList_inj he1
          exact ⟨rfl, !dBit, ⟨d.slot0, d.slot1, d.slotOut⟩, hSub,
            fun k hk => ⟨(hM k hk).1.trans (hS0Eq k hk).1,
              (hM k hk).2.trans (by rw [(hS0Eq k hk).2])⟩, Or.inr ⟨rfl, rfl, hv.symm⟩⟩
        · rw [Function.update_of_ne he1] at hv
          by_cases he0 : eOpenList (cap κ) κ otId s0' d0' br sl = l0
          · rw [he0, Function.update_self, Option.some.injEq] at hv
            obtain ⟨_, rfl, hM⟩ := eOpenList_inj he0
            exact ⟨rfl, dBit, ⟨d.slot0, d.slot1, d.slotOut⟩, hSub,
              fun k hk => ⟨(hM k hk).1.trans (hS0Eq k hk).1,
                (hM k hk).2.trans (by rw [(hS0Eq k hk).2])⟩, Or.inl ⟨rfl, rfl, hv.symm⟩⟩
          · rw [Function.update_of_ne he0] at hv
            exact nomatch (hS0.noEarlyEOpen s0' d0' br sl hsl
              (by simp [hph, SimSenderPhase.stage]) ▸ hv))
  case rtrack =>
    exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl,
      fun _ _ => ⟨rfl, rfl⟩, fun h => by simp [tr'] at h,
      ⟨by simp [hph, SimSenderPhase.stage], by simp [hph, SimSenderPhase.data?]⟩,
      fun _ _ _ _ _ _ _ hv => by
        simpa only [op', op1, op0, l0, l1, Function.update_of_ne alignList_ne_eOpenList] using hv⟩

/-! ### Top-level outer-step preservation: `midInv_step_senderStep` and `midInv_step_deliverD` -/

private theorem runWith_pure_goodInv {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sNext sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    {r rOut : ComOTNetR}
    (hx : ((rOut, sim'), ideal') ∈
      (ProbOracleComp.runWith (idealPureOracle C) (pure (r, sNext)) ideal).support)
    (hInv : GoodInv C cap otCap κ sNext ideal track) :
    GoodInv C cap otCap κ sim' ideal' track := by
  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
  rcases hx with ⟨⟨_, rfl⟩, rfl⟩
  exact hInv

private theorem runWith_sender_abort_goodInv {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    {sender : Fin 2} {otId : ℕ} {rOut : ComOTNetR}
    (hInv : GoodInv C cap otCap κ s1 ideal track) (hC : sender ∉ C) (hot : otId < otCap κ)
    (hSt : 1 ≤ (s1.simSender sender otId).stage ∧ (s1.simSender sender otId).stage ≤ 12)
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (do let _ ← queryNet (.inr (.abortOT sender otId sender))
          return (ComOTNetR.ack, s1.setSender sender otId .aborted)) ideal).support) :
    GoodInv C cap otCap κ sim' ideal' track := by
  have hNe : s1.simSender sender otId ≠ .idle ∧ (∀ sc sl, s1.simSender sender otId ≠ .done sc sl) ∧
      s1.simSender sender otId ≠ .aborted := by
    cases h : s1.simSender sender otId <;> simp only [h, SimSenderPhase.stage] at hSt ⊢ <;>
      first | omega | exact ⟨by simp, fun _ _ => by simp, by simp⟩
  rw [ProbOracleComp.runWith_bind] at hx
  erw [ProbOracleComp.runWith_query] at hx
  simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ProbOracleComp.runWith_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
  rcases hx with ⟨⟨_, rfl⟩, rfl⟩
  exact goodInv_sender_abort hInv hC hot hNe.1 hNe.2.1 hNe.2.2

private theorem runWith_sender_check2 {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    {sender : Fin 2} {otId : ℕ} {rOut : ComOTNetR} (p1 p2 : Bool)
    (body : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState))
    (hInv : GoodInv C cap otCap κ s1 ideal track) (hC : sender ∉ C) (hot : otId < otCap κ)
    (hSt : 1 ≤ (s1.simSender sender otId).stage ∧ (s1.simSender sender otId).stage ≤ 12)
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (if (!p1 && (s1.simHCom.hcom.bank (1 - sender)).aborted) ||
          (!p2 && (s1.simHCom.hcom.bank (1 - sender)).aborted) then
        (do let _ ← queryNet (.inr (.abortOT sender otId sender))
            return (ComOTNetR.ack, s1.setSender sender otId .aborted))
      else if p1 && p2 then body else pure (.ack, s1)) ideal).support)
    (hBody : p1 = true → p2 = true →
      ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C) body ideal).support →
      GoodInv C cap otCap κ sim' ideal' track) :
    GoodInv C cap otCap κ sim' ideal' track := by
  by_cases ha : ((!p1 && (s1.simHCom.hcom.bank (1 - sender)).aborted) ||
      (!p2 && (s1.simHCom.hcom.bank (1 - sender)).aborted)) = true
  · simp only [ha, ↓reduceIte] at hx
    exact runWith_sender_abort_goodInv hInv hC hot hSt hx
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hx
    by_cases hb : (p1 && p2) = true
    · simp only [hb, ↓reduceIte] at hx
      exact hBody ((Bool.and_eq_true _ _).mp hb).1 ((Bool.and_eq_true _ _).mp hb).2 hx
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx
      exact runWith_pure_goodInv hx hInv

private theorem runWith_sender_openCheck {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    {sender : Fin 2} {otId : ℕ} {rOut : ComOTNetR}
    (ov : Option Bool) (target : Bool)
    (body : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState))
    (hInv : GoodInv C cap otCap κ s1 ideal track) (hC : sender ∉ C) (hot : otId < otCap κ)
    (hSt : 1 ≤ (s1.simSender sender otId).stage ∧ (s1.simSender sender otId).stage ≤ 12)
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (match ov with
       | some v =>
         if v == target then body
         else (do let _ ← queryNet (.inr (.abortOT sender otId sender))
                  return (ComOTNetR.ack, s1.setSender sender otId .aborted))
       | none => pure (.ack, s1)) ideal).support)
    (hBody : ov = some target →
      ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C) body ideal).support →
      GoodInv C cap otCap κ sim' ideal' track) :
    GoodInv C cap otCap κ sim' ideal' track := by
  cases hov : ov with
  | none =>
    simp only [hov] at hx
    exact runWith_pure_goodInv hx hInv
  | some v =>
    simp only [hov] at hx
    by_cases hm : (v == target) = true
    · simp only [hm, ↓reduceIte] at hx
      exact hBody (by rw [hov, beq_iff_eq.mp hm]) hx
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hx
      exact runWith_sender_abort_goodInv hInv hC hot hSt hx

private theorem runWith_sender_abortIf {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    {sender : Fin 2} {otId : ℕ} {rOut : ComOTNetR} (cond : Bool)
    (body : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState))
    (hInv : GoodInv C cap otCap κ s1 ideal track) (hC : sender ∉ C) (hot : otId < otCap κ)
    (hSt : 1 ≤ (s1.simSender sender otId).stage ∧ (s1.simSender sender otId).stage ≤ 12)
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (if cond then
        (do let _ ← queryNet (.inr (.abortOT sender otId sender))
            return (ComOTNetR.ack, s1.setSender sender otId .aborted))
      else body) ideal).support)
    (hBody : cond = false →
      ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C) body ideal).support →
      GoodInv C cap otCap κ sim' ideal' track) :
    GoodInv C cap otCap κ sim' ideal' track := by
  by_cases hc : cond = true
  · simp only [hc, ↓reduceIte] at hx
    exact runWith_sender_abort_goodInv hInv hC hot hSt hx
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hx
    exact hBody hcf hx

private theorem runWith_sender_pureAck {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {s1 sim' : ComOTSimState} {ideal ideal' : ComOTState} {track : MidTrack}
    {rOut : ComOTNetR} (cond : Bool)
    (body : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState))
    (hInv : GoodInv C cap otCap κ s1 ideal track)
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (if cond then body else pure (.ack, s1)) ideal).support)
    (hBody : cond = true →
      ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C) body ideal).support →
      GoodInv C cap otCap κ sim' ideal' track) :
    GoodInv C cap otCap κ sim' ideal' track := by
  by_cases hc : cond = true
  · simp only [hc, ↓reduceIte] at hx
    exact hBody hc hx
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hx
    exact runWith_pure_goodInv hx hInv

private theorem runWith_pair_pure {C : Finset (Fin 2)} {ideal ideal' : ComOTState}
    {m : ProbOracleComp FComOTRoutedSpec (Bool × Bool)}
    {f : Bool × Bool → ComOTNetR × ComOTSimState}
    {rOut : ComOTNetR} {sim' : ComOTSimState}
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (do let p ← m; pure (f p)) ideal).support) :
    ∃ p : Bool × Bool, (p, ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C) m ideal).support ∧
      sim' = (f p).2 := by
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hx
  obtain ⟨⟨p, idA⟩, hPair, hx2⟩ := hx
  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx2
  rcases hx2 with ⟨hOut, hId⟩
  exact ⟨p, hId.symm ▸ hPair, congrArg Prod.snd hOut⟩

private theorem runWith_sample_branchPair {C : Finset (Fin 2)} {ideal ideal' : ComOTState}
    {sel target b0 b1 : Bool}
    (hx : ((b0, b1), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (do let b ← ProbOracleComp.sample unifBool
          pure (if sel then (b, target) else (target, b))) ideal).support) :
    ideal' = ideal ∧ (if sel then b1 else b0) = target := by
  rw [ProbOracleComp.runWith_sample_bind] at hx
  simp only [ProbOracleComp.runWith_pure] at hx
  supp_cases hx with ⟨_, _, hEq, rfl⟩
  refine ⟨rfl, ?_⟩
  cases sel <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq ⊢ <;>
    rcases hEq with ⟨rfl, rfl⟩ <;> rfl

private theorem runWith_sampleTwoBools {C : Finset (Fin 2)} {ideal ideal' : ComOTState}
    {p : Bool × Bool}
    (hx : (p, ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (do let x0 ← ProbOracleComp.sample unifBool
          let x1 ← ProbOracleComp.sample unifBool
          pure (x0, x1)) ideal).support) :
    ideal' = ideal := by
  rw [ProbOracleComp.runWith_sample_bind] at hx
  supp_cases hx with ⟨_, _, hx2⟩
  rw [ProbOracleComp.runWith_sample_bind] at hx2
  supp_cases hx2 with ⟨_, _, hx3⟩
  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx3
  exact hx3.2

private theorem runWith_coinOpen_step {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2}
    {otId idx : ℕ} {d : SimSenderData} {s1 sim' : ComOTSimState} {ideal ideal' : ComOTState}
    {rOut : ComOTNetR}
    (hx : ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
      (do
        let (j, k) := decodePair κ idx
        let cS ← ProbOracleComp.sample unifBool
        let cBit := cS ^^ d.cRBits idx
        let audIdx := rotIdx κ j k cBit
        let (a0, sA) ← ensureABit sender otId audIdx false s1
        let (a1, sB) ← ensureABit sender otId audIdx true sA
        let s3 ← if (1 - sender) ∈ C then
            (do
              let survIdx := rotIdx κ j k (!cBit)
              let bSurv := ((s1.simHCom.hcom.bank (1 - sender)).bits
                (bSlot c κ otId j k (!cBit))).getD false
              let (_, s') ← ensureABit sender otId survIdx bSurv sB
              pure s')
          else pure sB
        let s4 := ((s3.openSlot sender [cSSlot c κ otId j k] cS).openSlot
          sender [a0Slot c κ otId j k cBit] a0).openSlot sender [a1Slot c κ otId j k cBit] a1
        let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
        let next := if idx + 1 < numPairs κ then .coinOpen d' (idx + 1) else .auditVerify d' 0
        return (ComOTNetR.ack, s4.setSender sender otId next)) ideal).support) :
    ∃ (cS a0 a1 : Bool) (s3 : ComOTSimState),
      ideal' = ideal ∧
      sim' = (((s3.openSlot sender [cSSlot c κ otId (decodePair κ idx).1 (decodePair κ idx).2]
          cS).openSlot sender [a0Slot c κ otId (decodePair κ idx).1 (decodePair κ idx).2
          (cS ^^ d.cRBits idx)] a0).openSlot sender [a1Slot c κ otId (decodePair κ idx).1
          (decodePair κ idx).2 (cS ^^ d.cRBits idx)] a1).setSender sender otId
        (if idx + 1 < numPairs κ then
          .coinOpen { d with cSBits := Function.update d.cSBits idx cS } (idx + 1)
         else .auditVerify { d with cSBits := Function.update d.cSBits idx cS } 0) ∧
      (s3.simHCom = s1.simHCom ∧ s3.simFOT = s1.simFOT ∧
        s3.simSender = s1.simSender ∧ s3.simRecv = s1.simRecv ∧
        s3.simSenderAnn = s1.simSenderAnn ∧ s3.simRecvAnn = s1.simRecvAnn ∧
        s3.simSentCoinR = s1.simSentCoinR) ∧
      s3.simABits sender otId (rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2
        (cS ^^ d.cRBits idx)) false = some a0 ∧
      s3.simABits sender otId (rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2
        (cS ^^ d.cRBits idx)) true = some a1 ∧
      ((1 - sender) ∈ C → (s3.simABits sender otId
        (rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 (!(cS ^^ d.cRBits idx)))
        (((s1.simHCom.hcom.bank (1 - sender)).bits (bSlot c κ otId
          (decodePair κ idx).1 (decodePair κ idx).2 (!(cS ^^ d.cRBits idx)))).getD
          false)).isSome = true) ∧
      (∀ sa ota ra ba, (s1.simABits sa ota ra ba).isSome = true →
        s3.simABits sa ota ra ba = s1.simABits sa ota ra ba) ∧
      (∀ sa ota ra ba, s3.simABits sa ota ra ba ≠ s1.simABits sa ota ra ba →
        sa = sender ∧ ota = otId ∧
        (ra = rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 (cS ^^ d.cRBits idx) ∨
          ((1 - sender) ∈ C ∧
            ra = rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 (!(cS ^^ d.cRBits idx)) ∧
            ba = ((s1.simHCom.hcom.bank (1 - sender)).bits (bSlot c κ otId
              (decodePair κ idx).1 (decodePair κ idx).2 (!(cS ^^
                d.cRBits idx)))).getD false))) := by
  rw [ProbOracleComp.runWith_sample_bind] at hx
  simp only [PMF.mem_support_bind_iff] at hx
  obtain ⟨cS, _, hx1⟩ := hx
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hx1
  obtain ⟨⟨⟨a0, sA⟩, idA⟩, hA0, hx2⟩ := hx1
  obtain ⟨hidA, hA_H, hA_F, hA_S, hA_R, hA_SA, hA_RA, hA_CR, hA_val, hA_ne, hA_ext⟩ :=
    runWith_ensureABit hA0
  subst idA
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hx2
  obtain ⟨⟨⟨a1, sB⟩, idB⟩, hA1, hx3⟩ := hx2
  obtain ⟨hidB, hB_H, hB_F, hB_S, hB_R, hB_SA, hB_RA, hB_CR, hB_val, hB_ne, hB_ext⟩ :=
    runWith_ensureABit hA1
  subst idB
  have hA0B : sB.simABits sender otId (rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2
      (cS ^^ d.cRBits idx)) false = some a0 := by
    rw [hB_ne _ _ _ _ (Or.inr (Or.inr (Or.inr (by simp)))), hA_val]
  by_cases hRC : (1 - sender) ∈ C
  · simp only [hRC, ↓reduceIte] at hx3
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hx3
    obtain ⟨⟨s3, id3⟩, hS3, hx4⟩ := hx3
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx4
    rcases hx4 with ⟨⟨_, hSim'⟩, hId'⟩
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hS3
    obtain ⟨⟨⟨v3, s3'⟩, id3'⟩, hSv, hPure⟩ := hS3
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hPure
    rcases hPure with ⟨hEqS3, hEqId3⟩
    subst hEqS3 hEqId3
    obtain ⟨hid3', hC_H, hC_F, hC_S, hC_R, hC_SA, hC_RA, hC_CR, hC_val, hC_ne, hC_ext⟩ :=
      runWith_ensureABit hSv
    subst hid3'
    have hNeSide : rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 (cS ^^ d.cRBits idx) ≠
        rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 (!(cS ^^ d.cRBits idx)) := by
      cases cS ^^ d.cRBits idx <;> simp [rotIdx]
    exact ⟨cS, a0, a1, s3, hId', hSim',
      ⟨hC_H.trans (hB_H.trans hA_H), hC_F.trans (hB_F.trans hA_F), hC_S.trans (hB_S.trans hA_S),
        hC_R.trans (hB_R.trans hA_R), hC_SA.trans (hB_SA.trans hA_SA),
        hC_RA.trans (hB_RA.trans hA_RA), hC_CR.trans (hB_CR.trans hA_CR)⟩,
      by rw [hC_ne _ _ _ _ (Or.inr (Or.inr (Or.inl hNeSide))), hA0B],
      by rw [hC_ne _ _ _ _ (Or.inr (Or.inr (Or.inl hNeSide))), hB_val],
      fun _ => by simp [hC_val],
      fun sa ota ra ba hs0 => by
        have ha := hA_ext sa ota ra ba hs0
        have hb := hB_ext sa ota ra ba (ha.symm ▸ hs0)
        exact (hC_ext sa ota ra ba ((hb.trans ha).symm ▸ hs0)).trans (hb.trans ha),
      fun sa ota ra ba hDiff => by
        by_contra hNot
        exact hDiff ((hC_ne sa ota ra ba (by tauto)).trans
          ((hB_ne sa ota ra ba (by tauto)).trans (hA_ne sa ota ra ba (by tauto))))⟩
  · simp only [hRC, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      PMF.pure_bind, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx3
    rcases hx3 with ⟨⟨_, hSim'⟩, hId'⟩
    exact ⟨cS, a0, a1, sB, hId', hSim',
      ⟨hB_H.trans hA_H, hB_F.trans hA_F, hB_S.trans hA_S, hB_R.trans hA_R,
        hB_SA.trans hA_SA, hB_RA.trans hA_RA, hB_CR.trans hA_CR⟩,
      hA0B, hB_val, fun h => absurd h hRC,
      fun sa ota ra ba hs0 => by
        have ha := hA_ext sa ota ra ba hs0
        exact (hB_ext sa ota ra ba (ha.symm ▸ hs0)).trans ha,
      fun sa ota ra ba hDiff => by
        by_contra hNot
        exact hDiff ((hB_ne sa ota ra ba (by tauto)).trans (hA_ne sa ota ra ba (by tauto)))⟩

/-- `midInv` is preserved under outer `senderStep` network queries. -/
theorem midInv_step_senderStep (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId : ℕ) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
      (.inr (.inr (.outer (.senderStep sender otId))))).run s)).support) :
    midInv cap otCap κ C y.2 := by
  refine midInv_outer_party_sync_step (.senderStep sender otId) sender sender otId s hs y hy
    (simHandleSenderStep C (cap κ) (otCap κ) κ sender otId) _ (fun _ => rfl) (fun _ => rfl)
    (fun _ _ hC => ⟨by simp [shouldEscape, hC], by simp [updateTrack, hC]⟩)
    fun sim ideal track _ hC s1 _ hInv1 hH1 hF1 _ _ hNotIdleHot _ hSamePh _ hTrS _
      rOut sim' ideal' hx hEsc => ?_
  have hTrNoop := fun ph => hTrS ph sim'
  cases hph1 : s1.simSender sender otId with
  | rotSend d idx =>
    rw [hTrNoop _ hph1 trivial]
    exact runWith_pure_goodInv (by simpa only [hph1] using hx)
      (goodInv_senderStep_rotSend hInv1 hC (hNotIdleHot (by simp [hph1])) hph1)
  | waitRecvRot d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    rw [hTrNoop _ hph1 trivial]
    simp only [hph1] at hx
    exact runWith_sender_check2 _ _ _ hInv1 hC hot (by simp [hph1, SimSenderPhase.stage]) hx
      fun h1 h2 hx =>
      runWith_pure_goodInv hx (goodInv_senderStep_waitRecvRot hInv1 hC hot hph1 h1 h2)
  | coinCommit d idx =>
    rw [hTrNoop _ hph1 trivial]
    exact runWith_pure_goodInv (by simpa only [hph1] using hx)
      (goodInv_senderStep_coinCommit hInv1 hC (hNotIdleHot (by simp [hph1])) hph1)
  | coinOpen d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    obtain ⟨cS, a0, a1, s3, rfl, hSimEq, h3Aux, h3a0, h3a1, h3sv, h3ext, h3dom⟩ :=
      runWith_coinOpen_step (by simpa only [hph1] using hx)
    have hSimCS : (sim'.simHCom.hcom.bank sender).opened
        [cSSlot (cap κ) κ otId (idx / privRep κ) (idx % privRep κ)] = some cS := by
      simpa only [hSimEq, ComOTSimState.setSender, openSlot_bank_self, h3Aux.1, decodePair] using
        (coinOpen_op_props (c := cap κ) (otId := otId)
          (by simpa [hph1] using (hInv1.senderSlot sender hC otId hot).idxBounds)
          (cS ^^ d.cRBits idx) cS a0 a1 (s1.simHCom.hcom.bank sender).opened).1
    rw [show updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim sim' track = track.set sender otId (coinOpenTrack C (cap κ) κ sender otId idx cS d
          s1 s3 (track sender otId)) by
      simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte,
        updateTrackSenderStep, hph0, hSimCS, Option.getD_some]
      simp only [hSimEq, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
        recvSideSafe, hH1, hF1, coinOpenTrack]
      rfl] at hEsc ⊢
    exact hSimEq ▸ goodInv_senderStep_coinOpen hInv1 hC hot hph1 cS a0 a1 h3Aux h3a0 h3a1 h3sv
      h3ext h3dom fun hRC => by simpa [shouldEscape, hC, hRC, hot, hph0, MidTrack.set] using hEsc
  | auditVerify d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    rw [hTrNoop _ hph1 trivial]
    simp only [hph1] at hx
    refine runWith_sender_check2 _ _ _ hInv1 hC hot (by simp [hph1, SimSenderPhase.stage]) hx
      fun _ _ hx => ?_
    cases hbo : (s1.simHCom.hcom.bank (1 - sender)).opened [bSlot (cap κ) κ otId
        (decodePair κ idx).1 (decodePair κ idx).2 (d.cSBits idx ^^ d.cRBits idx)] with
    | none => exact runWith_pure_goodInv (by simpa only [hbo] using hx) hInv1
    | some bVal =>
      cases hyo : (s1.simHCom.hcom.bank (1 - sender)).opened [ySlot (cap κ) κ otId
          (decodePair κ idx).1 (decodePair κ idx).2 (d.cSBits idx ^^ d.cRBits idx)] with
      | none => exact runWith_pure_goodInv (by simpa only [hbo, hyo] using hx) hInv1
      | some yVal =>
        simp only [hbo, hyo] at hx
        by_cases hm : (yVal == (s1.simABits sender otId (rotIdx κ (decodePair κ idx).1
            (decodePair κ idx).2 (d.cSBits idx ^^ d.cRBits idx)) bVal).getD false) = true
        · exact runWith_pure_goodInv (by simpa only [hm, ↓reduceIte] using hx)
            (goodInv_senderStep_auditVerify hInv1 hC hot hph1 hbo hyo (beq_iff_eq.mp hm))
        · exact runWith_sender_abort_goodInv hInv1 hC hot (by simp [hph1, SimSenderPhase.stage])
            (by simpa only [hm, Bool.false_eq_true, ↓reduceIte] using hx)
  | waitDelta d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    let ld := [bSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2
      (!(d.cSBits idx ^^ d.cRBits idx)), uSlot (cap κ) κ otId]
    by_cases h2 : (s1.simHCom.hcom.bank (1 - sender)).openDelivered ld = true
    · simp only [ld, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx
      cases hdo : (s1.simHCom.hcom.bank (1 - sender)).opened ld with
      | none =>
        simp only [updateTrack, updateTrackSenderStep, hC, hot, hph0, ← hH1, hdo, ld,
          MidTrack.set_self_eq, not_false_eq_true, and_self, ↓reduceIte, h2]
        exact runWith_pure_goodInv (by simpa only [ld, hdo] using hx) hInv1
      | some deltaVal =>
        simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte,
          updateTrackSenderStep, hph0, ← hH1, h2, hdo, ld]
        exact runWith_pure_goodInv (by simpa only [ld, hdo] using hx)
          (goodInv_senderStep_waitDelta hInv1 hC hot hph1 hdo)
    · simp only [updateTrack, updateTrackSenderStep, hC, hot, hph0, ← hH1, Bool.eq_false_iff.mpr h2,
        ld, MidTrack.set_self_eq, not_false_eq_true, and_self, ↓reduceIte, Bool.false_eq_true]
      simp only [ld, Bool.eq_false_iff.mpr h2, Bool.not_false, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte] at hx
      exact runWith_sender_abortIf _ _ hInv1 hC hot (by simp [hph1, SimSenderPhase.stage]) hx
        fun _ hx => runWith_pure_goodInv hx hInv1
  | openAlign d j =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    have hl01 : alignList (cap κ) κ otId surv delta true j ≠
        alignList (cap κ) κ otId surv delta false j := fun h => by
      have hjLt := (show 1 ≤ j ∧ j < majWidth κ by
        simpa [hph1] using (hInv1.senderSlot sender hC otId hot).idxBounds).2
      have hM := (alignList_inj hjLt hjLt h).2.2 0 (privRep_pos κ)
      cases delta 0 0 <;> simp at hM
    have hP : ∃ d0 d1, ideal' = ideal ∧
        sim' = ((s1.openSlot sender (alignList (cap κ) κ otId surv delta false j) d0).openSlot
          sender (alignList (cap κ) κ otId surv delta true j) d1).setSender sender otId
          (let d' : SimSenderData := { d with align0 := Function.update d.align0 j d0,
                                              align1 := Function.update d.align1 j d1 }
           if j + 1 < majWidth κ then .openAlign d' (j + 1) else .verifyZ d' 0) ∧
        ((1 - sender) ∈ C →
          (if ((s1.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
           then d1 else d0) = (simBlockABranch (cap κ) κ sender otId j d s1 ^^
            simBlockABranch (cap κ) κ sender otId 0 d s1)) := by
      by_cases hRC : (1 - sender) ∈ C <;> simp only [hRC, ↓reduceIte] at hx <;>
        obtain ⟨⟨d0, d1⟩, hPair, hSim'⟩ := runWith_pair_pure hx
      · obtain ⟨hId, hT⟩ := runWith_sample_branchPair hPair
        exact ⟨d0, d1, hId, hSim', fun _ => hT⟩
      · exact ⟨d0, d1, runWith_sampleTwoBools hPair, hSim', fun h => absurd h hRC⟩
    obtain ⟨d0, d1, rfl, hSim', hCorAl⟩ := hP
    rw [show updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim sim' track = track.set sender otId { track sender otId with
          sAlign0 := Function.update (track sender otId).sAlign0 j d0
          sAlign1 := Function.update (track sender otId).sAlign1 j d1
          sOpenedAlign := j + 1 } by
      simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte,
        updateTrackSenderStep, hph0, hSim', surv, delta, ComOTSimState.setSender,
        openSlot_bank_self, Function.update_self, Function.update_of_ne hl01.symm,
        Option.getD_some]]
    exact hSim' ▸ goodInv_senderStep_openAlign hInv1 hC hot d0 d1 hph1 hCorAl
  | verifyZ d j =>
    have hot := hNotIdleHot (by simp [hph1])
    rw [hTrNoop _ hph1 trivial]
    simp only [hph1] at hx
    exact runWith_sender_check2 _ _ _ hInv1 hC hot (by simp [hph1, SimSenderPhase.stage]) hx
      fun h _ hx =>
        runWith_sender_openCheck _ _ _ hInv1 hC hot (by simp [hph1, SimSenderPhase.stage]) hx
          fun z hx => runWith_pure_goodInv hx (goodInv_senderStep_verifyZ hInv1 hC hot hph1 h z)
  | verifyCirc d g =>
    have hot := hNotIdleHot (by simp [hph1])
    have hSt : 1 ≤ (s1.simSender sender otId).stage ∧ (s1.simSender sender otId).stage ≤ 12 := by
      simp [hph1, SimSenderPhase.stage]
    rw [hTrNoop _ hph1 trivial]
    have hg : g < (majCircuit κ).gates.length := by
      simpa [hph1] using (hInv1.senderSlot sender hC otId hot).idxBounds
    simp only [hph1, List.getElem?_eq_getElem hg] at hx
    refine runWith_sender_abortIf _ _ hInv1 hC hot hSt hx fun _ hx => ?_
    cases hgt : (majCircuit κ).gates[g]'hg with
    | xor dst srcs const =>
      simp only [hgt, MajGate.dst] at hx
      exact runWith_sender_abortIf _ _ hInv1 hC hot hSt hx fun _ hx =>
        runWith_sender_pureAck _ _ hInv1 hx fun h3b hx =>
          runWith_sender_openCheck _ _ _ hInv1 hC hot hSt hx fun hxo hx =>
            runWith_pure_goodInv hx (goodInv_senderStep_verifyCirc hInv1 hC hot hph1 hg
              (by simpa [hgt, MajGate.dst] using ((Bool.and_eq_true _ _).mp h3b).1)
              (by simpa [hgt] using hxo))
    | and dst a b =>
      simp only [hgt, MajGate.dst] at hx
      cases ha : s1.simHCom.andSlots (1 - sender) (majWireSlot (cap κ) κ otId dst) with
      | verified a' b' =>
        simp only [ha] at hx
        by_cases hW : (decide (a' = majWireSlot (cap κ) κ otId a) &&
            decide (b' = majWireSlot (cap κ) κ otId b)) = true
        · simp only [hW, ↓reduceIte] at hx
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true] using hW
          exact runWith_sender_pureAck _ _ hInv1 hx fun hD hx =>
            runWith_pure_goodInv hx (goodInv_senderStep_verifyCirc hInv1 hC hot hph1 hg
              (by simpa [hgt, MajGate.dst] using hD) (by simpa [hgt] using ha))
        · simp only [hW, Bool.false_eq_true, ↓reduceIte] at hx
          exact runWith_sender_abortIf _ _ hInv1 hC hot hSt hx fun _ hx =>
            runWith_pure_goodInv hx hInv1
      | aborted => exact runWith_sender_abort_goodInv hInv1 hC hot hSt (by simpa only [ha] using hx)
      | idle | pending _ _ =>
        simp only [ha] at hx
        exact runWith_sender_abortIf _ _ hInv1 hC hot hSt hx fun _ hx =>
          runWith_pure_goodInv hx hInv1
  | waitFinal d slotC e0 e1 =>
    have hot := hNotIdleHot (by simp [hph1])
    rw [hTrNoop _ hph1 trivial]
    simp only [hph1] at hx
    exact runWith_sender_check2 _ _ _ hInv1 hC hot (by simp [hph1, SimSenderPhase.stage]) hx
      fun hComDel _ hx =>
      runWith_sender_openCheck _ _ _ hInv1 hC hot (by simp [hph1, SimSenderPhase.stage]) hx
        fun hfo hx => by
          erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hx
          simp only [idealPureOracle, PMF.pure_bind, routedPure_inr] at hx
          exact runWith_pure_goodInv hx (goodInv_senderStep_waitFinal hInv1 hC hot hph1 hComDel hfo)
  | idle | waitCoinR _ _ | waitD _ | done _ _ | aborted =>
    rw [hTrNoop _ hph1 trivial]
    exact runWith_pure_goodInv (by simpa only [hph1] using hx) hInv1

/-- `midInv` is preserved under outer `deliverD` network queries. -/
theorem midInv_step_deliverD (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId slotC : ℕ) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (comOTMidMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
      (.inr (.inr (.outer (.deliverD sender otId slotC))))).run s)).support) :
    midInv cap otCap κ C y.2 := by
  refine midInv_outer_party_step (.deliverD sender otId slotC) sender s hs y hy
    (simHandleDeliverD C (cap κ) (otCap κ) κ sender otId slotC) (fun _ => rfl)
    (fun _ _ hC => ⟨rfl, by simp [updateTrack, hC]⟩)
    fun sim ideal track hs hC _ sim' ideal' hx _ => ?_
  obtain ⟨s1, hs1Run, hInv1, hH1, _, _, _, hS1, _⟩ := runWith_simSyncOT_ext hs sender otId
  simp only [simHandleDeliverD, ProbOracleComp.runWith_bind, hs1Run, PMF.pure_bind] at hx
  cases hph1 : s1.simSender sender otId with
  | waitD d =>
    have hph0 : sim.simSender sender otId = .waitD d := by
      rcases hS1 with hEq | ⟨_, _, hRS⟩
      · exact hEq.symm.trans hph1
      · exact absurd (hph1 ▸ hRS) (by simp)
    have hot : otId < otCap κ := by
      by_contra hge
      exact absurd ((hInv1.outOfRangeIdle sender otId (by omega)).1.symm.trans hph1) (by simp)
    simp only [hph1] at hx
    let ld := dOpenList (cap κ) κ otId slotC
    let rBank := s1.simHCom.hcom.bank (1 - sender)
    by_cases hCond : (decide (slotC < cap κ) &&
        (if (1 - sender) ∈ C then true else s1.simRecvAnn sender otId == some ⟨slotC,
          d.slotOut⟩)) = true
    · simp only [hCond, ↓reduceIte] at hx
      by_cases hAb : ((!rBank.comDelivered slotC && rBank.aborted) ||
          (!rBank.openDelivered ld && rBank.aborted)) = true
      · dsimp only [ld, rBank] at hAb
        simp only [hAb, ↓reduceIte] at hx
        rw [ProbOracleComp.runWith_bind] at hx
        erw [ProbOracleComp.runWith_query] at hx
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0,
          ComOTSimState.setSender, Function.update_self]
        exact goodInv_sender_abort hInv1 hC hot (by simp [hph1]) (fun _ _ => by simp [hph1])
          (by simp [hph1])
      · dsimp only [ld, rBank] at hAb
        simp only [hAb, Bool.false_eq_true, ↓reduceIte] at hx
        by_cases hDel : (rBank.comDelivered slotC && rBank.openDelivered ld) = true
        · dsimp only [ld, rBank] at hDel
          simp only [hDel, ↓reduceIte] at hx
          cases hdo : rBank.opened ld with
          | none =>
            dsimp only [ld, rBank] at hdo
            simp only [hdo, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
              Prod.mk.injEq] at hx
            rcases hx with ⟨⟨_, rfl⟩, rfl⟩
            simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0, hph1]
            exact hInv1
          | some dBit =>
            dsimp only [ld, rBank] at hdo
            simp only [hdo] at hx
            obtain ⟨hslotC, hAuthB⟩ := by simpa [Bool.and_eq_true] using hCond
            have hCDel := ((Bool.and_eq_true _ _).mp hDel).1
            let surv0 := survSide κ d.cSBits d.cRBits 0
            let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
            have hPairRes : ∃ e0 e1 : Bool,
                sim' = ((s1.openSlot sender (eOpenList (cap κ) κ otId surv0 delta0 dBit d.slot0)
                    e0).openSlot sender (eOpenList (cap κ) κ otId surv0 delta0 (!dBit) d.slot1)
                    e1).setSender sender otId (.waitFinal d slotC e0 e1) ∧
                ideal'.otCap = ideal.otCap ∧ ideal'.hcomAnd = ideal.hcomAnd ∧
                (∀ s2 ot2, s2 ≠ sender ∨ ot2 ≠ otId →
                  ideal'.otSlots s2 ot2 = ideal.otSlots s2 ot2) ∧
                ((1 - sender) ∉ C → ideal'.otSlots sender otId = ideal.otSlots sender otId) ∧
                ((1 - sender) ∈ C →
                  (ideal'.otSlots sender otId).senderSub = (ideal.otSlots sender otId).senderSub ∧
                  (ideal'.otSlots sender otId).senderDelivered =
                    (ideal.otSlots sender otId).senderDelivered ∧
                  (ideal'.otSlots sender otId).senderAborted =
                    (ideal.otSlots sender otId).senderAborted ∧
                  (ideal'.otSlots sender otId).recvSub = some ⟨slotC, d.slotOut⟩ ∧
                  (ideal'.otSlots sender otId).recvDelivered = true ∧
                  ∃ z, (ideal'.otSlots sender otId).outputBit = some z ∧
                    let cBit := (rBank.bits slotC).getD false
                    (if cBit then e1 else e0) =
                      (simBlockABranch (cap κ) κ sender otId 0 d s1 ^^ z)) := by
              by_cases hRC : (1 - sender) ∈ C <;> simp only [hRC, ↓reduceIte] at hx <;>
                obtain ⟨⟨e0, e1⟩, hPair, rfl⟩ := runWith_pair_pure hx
              · have hS1 := hInv1.senderSlot sender hC otId hot
                have hSub := hS1.dataSub d (by simp [hph1, SimSenderPhase.data?])
                have hSubVal := hS1.idealSubValid _ hSub
                obtain ⟨hrNone, hrDelF, hrAbF⟩ := hS1.corruptRecvNoEarlySub hRC
                  (by simp [hph1, SimSenderPhase.stage])
                have hCSome : (rBank.bits slotC).isSome = true :=
                  (hInv1.bankRel (1 - sender)).comDelBits _ hCDel
                obtain ⟨cBit, hcBit⟩ := Option.isSome_iff_exists.mp hCSome
                obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.mp hSubVal.2.2.2.1
                obtain ⟨m1, hm1⟩ := Option.isSome_iff_exists.mp hSubVal.2.2.2.2
                have hIdC : (ideal.hcomAnd.hcom.bank (1 - sender)).bits slotC = some cBit :=
                  (hInv1.bankRel (1 - sender)).corruptBits hRC slotC hslotC ▸ hcBit
                have hCapR : (ideal.hcomAnd.hcom.bank (1 - sender)).cap = cap κ :=
                  (hInv1.bankRel (1 - sender)).idealCap
                let ideal1 := ideal.setOT sender otId
                  { ideal.otSlots sender otId with recvSub := some ⟨slotC, d.slotOut⟩ }
                let z0 := if cBit then m1 else m0
                let ideal2 := ideal1.setOT sender otId
                  { ideal1.otSlots sender otId with recvDelivered := true, outputBit := some z0 }
                have hStep1 : routedPure C ComOTState.stepInput ComOTState.stepBackdoor
                    (.inl (1 - sender, .comOTRecv otId slotC d.slotOut)) ideal =
                    (.inl none, ideal1) := by
                  simp [routedPure, hRC, ComOTState.stepInput, hInv1.otCapEq, hot,
                    hCapR, hslotC, hSubVal.2.2.1, hrNone, hIdC, ideal1]
                have hStep2 : routedPure C ComOTState.stepInput ComOTState.stepBackdoor
                    (.inr (.deliverRecvOT sender otId)) ideal1 = (.inr .ack, ideal2) := by
                  simp [routedPure, ComOTState.stepBackdoor, ideal1, ComOTState.setOT,
                    hInv1.otCapEq, hot, hrAbF, hrDelF, ComOTState.evalOT?, hSub, hm0, hm1, hIdC,
                    ideal2, z0]
                have hStep3 : routedPure C ComOTState.stepInput ComOTState.stepBackdoor
                    (.inl (1 - sender, .queryOT sender otId)) ideal2 =
                    (.inl (some (.otRecvDone sender otId d.slot0 d.slot1 d.slotOut z0)),
                      ideal2) := by
                  simp [routedPure, hRC, ComOTState.stepInput, show 1 - sender ≠ sender by omega,
                    ideal2, ideal1, ComOTState.setOT, hSub]
                rw [ProbOracleComp.runWith_bind] at hPair
                erw [ProbOracleComp.runWith_query] at hPair
                simp only [idealPureOracle, PMF.pure_bind, hStep1] at hPair
                rw [ProbOracleComp.runWith_bind] at hPair
                erw [ProbOracleComp.runWith_query] at hPair
                simp only [idealPureOracle, PMF.pure_bind, hStep2] at hPair
                rw [ProbOracleComp.runWith_bind] at hPair
                erw [ProbOracleComp.runWith_query] at hPair
                simp only [idealPureOracle, PMF.pure_bind, hStep3] at hPair
                obtain ⟨rfl, hT⟩ := runWith_sample_branchPair hPair
                refine ⟨e0, e1, rfl, by simp [ideal2, ideal1, ComOTState.setOT],
                  by simp [ideal2, ideal1, ComOTState.setOT],
                  fun s2 ot2 hne => (setOT_ne ideal1 sender s2 otId ot2 _ hne).trans
                    (setOT_ne ideal sender s2 otId ot2 _ hne),
                  fun h => absurd hRC h, fun _ => ⟨by simp [ideal2, ideal1, ComOTState.setOT],
                    by simp [ideal2, ideal1, ComOTState.setOT],
                    by simp [ideal2, ideal1, ComOTState.setOT],
                    by simp [ideal2, ideal1, ComOTState.setOT],
                    by simp [ideal2, ideal1, ComOTState.setOT], z0,
                    by simp [ideal2, ideal1, ComOTState.setOT], ?_⟩⟩
                dsimp only [rBank] at hcBit ⊢
                simp only [hcBit, Option.getD_some] at hT ⊢
                rw [hT, Bool.xor_comm]
              · rw [runWith_sampleTwoBools hPair]
                exact ⟨e0, e1, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ => rfl,
                  fun h => absurd h hRC⟩
            obtain ⟨e0, e1, rfl, hIdRest⟩ := hPairRes
            simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0,
              ComOTSimState.setSender, Function.update_self, ← hH1, hdo, Option.getD_some]
            exact goodInv_deliverD_step hInv1 hC hot hslotC hph1
              (fun hNC => by simpa [hNC] using hAuthB) hCDel hdo hIdRest
        · dsimp only [ld, rBank] at hDel
          simp only [hDel, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩
          simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0, hph1]
          exact hInv1
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0, hph1]
      exact hInv1
  | _ =>
    have hNotWD : ∀ d, sim.simSender sender otId ≠ .waitD d := fun d h0 => by
      rcases hS1 with hEq | ⟨hId, _⟩
      · exact absurd ((hEq.symm.trans hph1).symm.trans h0) (by simp)
      · exact absurd (hId.symm.trans h0) (by simp)
    simp only [hph1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.deliverD sender otId slotC)))
        sim sim' track = track := by
      cases h0 : sim.simSender sender otId with
      | waitD d => exact absurd h0 (hNotWD d)
      | _ => simp [updateTrack, h0]
    rw [hTrEq]
    exact hInv1

end Cslib.Crypto.Protocols.UC

