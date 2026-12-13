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
  unfold rotIdx; cases s
  · simp
  · simp; omega

private theorem pairIdx_div_mod (κ idx : ℕ) :
    pairIdx κ (idx / privRep κ) (idx % privRep κ) = idx :=
  pairIdx_decodePair κ idx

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
    supp_cases h with ⟨b, _, ⟨hEq, rfl⟩, rfl⟩; subst b
    have hNe : ∀ s1 ot1 r1 b1, (s1 ≠ sender ∨ ot1 ≠ otId ∨ r1 ≠ rIdx ∨ b1 ≠ which) →
        (s.setABit sender otId rIdx which v).simABits s1 ot1 r1 b1 = s.simABits s1 ot1 r1 b1 :=
      fun s1 ot1 r1 b1 hne => setABit_ne s sender s1 otId ot1 rIdx r1 which b1 v hne
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [ComOTSimState.setABit], hNe, ?_⟩
    intro s1 ot1 r1 b1 hSome
    by_cases hEq : s1 = sender ∧ ot1 = otId ∧ r1 = rIdx ∧ b1 = which
    · rcases hEq with ⟨rfl, rfl, rfl, rfl⟩; simp [hcur] at hSome
    · exact hNe s1 ot1 r1 b1 (by tauto)

/-! ### Shared honest-sender opening frame (`coinOpen`, `openAlign`, `deliverD`) -/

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
    (hOpUser : ∀ l, l.all (· < cap κ) = true → op' l = (sim.simHCom.hcom.bank sender).opened l)
    (hOpExt : ∀ l, ((sim.simHCom.hcom.bank sender).opened l).isSome = true → (op' l).isSome = true)
    (hOpOtherS : ∀ ot' ≠ otId, ∀ l, isSenderList (cap κ) κ ot' l →
      op' l = (sim.simHCom.hcom.bank sender).opened l)
    (hOpOtherR : ∀ ot', ∀ l, isRecvList (cap κ) κ ot' l →
      op' l = (sim.simHCom.hcom.bank sender).opened l)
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
    · subst hotEq; rw [hPhSelf]; unfold scratchOcc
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
  refine
    { otCapEq := by rw [hId.1]; exact hInv.otCapEq
      bankRel := fun q => by
        by_cases hqs : q = sender
        · subst hqs
          have hb1 := (hInv.bankRel q).of_open_scratch hs ⟨op', hBankSelf, hOpUser, hOpExt⟩
            (by rw [hAux.2.2.2.2.2]) hOccS
          exact hb1.congr rfl (by rw [hId.2.1]) rfl (by rw [hId.2.1]) rfl rfl
        · exact (hInv.bankRel q).congr (hBankOther q hqs) (by rw [hId.2.1])
            (by rw [hAux.2.2.2.2.2]) (by rw [hId.2.1])
            (funext fun ot => hPhNe q ot (Or.inl hqs)) (by rw [hAux.1])
      fotRel := hFot
      senderSlot := fun s1 hs1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩; exact hSNew
        · exact (hInv.senderSlot s1 hs1 ot1 hot1).of_other_open
            (hPhNe s1 ot1 (not_and_or.mp hEq)) (by rw [hAux.2.1]) (by rw [hAux.2.2.2.1])
            (hABNe s1 ot1 (not_and_or.mp hEq)) (fun _ _ _ => by rw [hAux.2.2.2.2.1])
            (hId.2.2.1 s1 ot1 (not_and_or.mp hEq))
            (MidTrack.set_ne track sender s1 otId ot1 tr' (not_and_or.mp hEq))
            (fun _ _ => by rw [hId.2.1]) (fun _ _ => by rw [hId.2.1])
            (fun _ _ => by
              by_cases hqs : 1 - s1 = sender
              · rw [hqs, hBankSelf]
              · rw [hBankOther _ hqs])
            (fun ids hRec => by
              by_cases hqs : 1 - s1 = sender
              · rw [hqs, hBankSelf]; exact hOpOtherR ot1 ids hRec
              · rw [hBankOther _ hqs])
            (fun ids hSnd => by
              by_cases hqs : s1 = sender
              · subst hqs
                have hne : ot1 ≠ otId := (not_and_or.mp hEq).resolve_left (not_not.mpr rfl)
                rw [hBankSelf]; exact hOpOtherS ot1 hne ids hSnd
              · rw [hBankOther _ hqs])
            (fun _ _ _ _ h => by rw [hAux.2.2.2.2.2]; exact h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs1 hC hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          have hR0 := hInv.recvSlot s1 hr1 ot1 hot1
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ⟨hSt5, hDatS⟩, hAlOp⟩ :=
            hRTrack hr1
          have hTrSelf : (track.set s1 ot1 tr') s1 ot1 = tr' := by simp [MidTrack.set]
          have hIdOT := hId.2.2.2 hr1
          exact
            { annMatch := fun sub h => by
                rw [hAux.2.2.1] at h; rw [hIdOT, hId.2.1]; exact hR0.annMatch sub h
              idealSubValid := fun sub h => by
                rw [hIdOT] at h; rw [hId.2.1]; exact hR0.idealSubValid sub h
              idleIff := by rw [hAux.1, hAux.2.2.1]; exact hR0.idleIff
              dataSub := fun d h => by rw [hAux.1] at h; rw [hIdOT]; exact hR0.dataSub d h
              doneIff := fun a b sl => by rw [hAux.1, hIdOT]; exact hR0.doneIff a b sl
              doneHasOut := fun a b sl h =>
                by rw [hAux.1] at h; rw [hIdOT]; exact hR0.doneHasOut a b sl h
              delHasSub := by rw [hIdOT]; exact hR0.delHasSub
              abortedIff := by rw [hAux.1, hIdOT]; exact hR0.abortedIff
              notBothDoneAborted := by rw [hIdOT]; exact hR0.notBothDoneAborted
              idxBounds := by rw [hAux.1]; exact hR0.idxBounds
              rCoinSentEq := by dsimp only; rw [hAux.1, hTrSelf, h1]; exact hR0.rCoinSentEq
              rAuditedEq := fun hNC => by
                dsimp only; rw [hAux.1, hTrSelf, h2]; exact hR0.rAuditedEq hNC
              rOpenedDeltaEq := by dsimp only; rw [hAux.1, hTrSelf, h3]; exact hR0.rOpenedDeltaEq
              rOpenedDEq := by dsimp only; rw [hAux.1, hTrSelf, h4]; exact hR0.rOpenedDEq
              rAlignZero := by rw [hTrSelf, h8, h9]; exact hR0.rAlignZero
              sentCoinRDom := fun p => by rw [hAux.2.2.2.1, hTrSelf, h1]; exact hR0.sentCoinRDom p
              trackDataMatch := fun d hd => by
                rw [hAux.1] at hd ⊢; dsimp only; rw [hTrSelf]
                obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := hR0.trackDataMatch d hd
                refine ⟨by simpa [h1, hAux.2.2.2.1] using t1,
                  by simpa [h1, h5, h6, hBankSelf] using t2,
                  by simpa [h5] using t3, by simpa [h3, h7] using t4,
                  by rw [h8]; exact t5, by rw [h9]; exact t6, fun j hj1 hj2 => ?_,
                  by simpa [h10] using t8⟩
                have hjLt : j < majWidth κ := by
                  have hBd := hR0.idxBounds
                  cases h0 : sim.simRecv s1 ot1 <;> simp only [h0] at hj2 hBd <;> omega
                obtain ⟨ha0, ha1⟩ := t7 j hj1 hj2
                rw [hBankSelf, h8, h9]; dsimp only
                exact ⟨hAlOp _ _ false j hj1 hjLt _ ha0, hAlOp _ _ true j hj1 hjLt _ ha1⟩
              noEscapeSend := fun hC => absurd hC hs
              afterRotRecv := fun j hj k hk side h => by
                rw [hAux.1, hTrSelf, h1] at h; rw [hBankSelf, hAux.2.2.2.2.1]
                exact hR0.afterRotRecv j hj k hk side h
              recvScratchHasSender := by
                rw [hBankOther (1 - s1) (show 1 - s1 ≠ s1 by omega), hAux.2.2.2.2.1]
                exact hR0.recvScratchHasSender
              afterWaitCoinS := fun hC => absurd hC hs
              corruptSendCoinTrack := fun hC => absurd hC hs
              sFailedAnyWitness := fun hC => absurd hC hs
              corruptSendAudPassed := fun hC => absurd hC hs
              corruptSendNoFailAfterAudit := fun hC => absurd hC hs
              corruptSenderNoEarlySub := fun hC => absurd hC hs
              honestPairSync := fun _ dR hdR pIdx hpIdx => by
                rw [hAux.1] at hdR hpIdx; rw [hTrSelf]
                obtain ⟨p1, p2, p3⟩ := hR0.honestPairSync hs dR hdR pIdx hpIdx
                obtain ⟨dS0, hdS0⟩ := Option.isSome_iff_exists.mp hDatS
                exact ⟨lt_of_lt_of_le p1 h11, by rw [(h12 pIdx p1).1]; exact p2,
                  fun _ _ _ => by rw [(h12 pIdx p1).2]; exact p3 dS0 hdS0 hSt5⟩
              rDeltaOpened := fun p hp => by
                rw [hTrSelf] at hp ⊢; rw [h3] at hp; dsimp only
                rw [h5, h7, hBankOther (1 - s1) (show 1 - s1 ≠ s1 by omega)]
                exact hR0.rDeltaOpened p hp
              rDeltaOpenDom := fun j hj k hk side v hv => by
                rw [hBankOther (1 - s1) (show 1 - s1 ≠ s1 by omega)] at hv
                dsimp only; rw [hTrSelf, h3, h5, h7]; exact hR0.rDeltaOpenDom j hj k hk side v hv
              rDBitOpened := fun hD d hd => by
                rw [hTrSelf] at hD ⊢; rw [h4] at hD; rw [hAux.1] at hd
                rw [h10, hBankOther (1 - s1) (show 1 - s1 ≠ s1 by omega)]
                exact hR0.rDBitOpened hD d hd
              rDOpenDom := fun sc hsc v hv => by
                rw [hBankOther (1 - s1) (show 1 - s1 ≠ s1 by omega)] at hv
                rw [hTrSelf, h4, h10]; exact hR0.rDOpenDom sc hsc v hv
              noEarlyFinalOpen := fun sOut sC e0 e1 hlt hSt => by
                rw [hAux.1, hTrSelf] at hSt; rw [hBankOther (1 - s1) (show 1 - s1 ≠ s1 by omega)]
                exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt (hSt.imp id fun ⟨_, hE⟩ => ⟨hs,
                  h13 hE⟩) }
        · exact (hInv.recvSlot s1 hr1 ot1 hot1).of_other_open (by rw [hAux.1]) (by rw [hAux.2.2.1])
            (hPhNe s1 ot1 (not_and_or.mp hEq)) (by rw [hAux.2.2.2.1])
            (fun _ _ _ _ => by rw [hAux.2.2.2.2.1]) (hId.2.2.1 s1 ot1 (not_and_or.mp hEq))
            (MidTrack.set_ne track sender s1 otId ot1 tr' (not_and_or.mp hEq))
            (fun _ _ => by rw [hId.2.1])
            (fun _ _ => by
              by_cases hqs : s1 = sender
              · rw [hqs, hBankSelf]
              · rw [hBankOther _ hqs])
            (fun ids hSnd => by
              by_cases hqs : s1 = sender
              · subst hqs
                have hne : ot1 ≠ otId := (not_and_or.mp hEq).resolve_left (not_not.mpr rfl)
                rw [hBankSelf]; exact hOpOtherS ot1 hne ids hSnd
              · rw [hBankOther _ hqs])
            (fun ids hRec => by
              by_cases hqs : 1 - s1 = sender
              · rw [hqs, hBankSelf]; exact hOpOtherR ot1 ids hRec
              · rw [hBankOther _ hqs])
            (fun _ _ _ h => by
              by_cases hqs : 1 - s1 = sender
              · rw [hqs, hBankSelf] at h; rw [hqs]; exact h
              · rw [hBankOther _ hqs] at h; exact h)
      corruptSenderIdle := fun s1 hC ot1 => by
        rw [hPhNe s1 ot1 (Or.inl fun h => hs (h ▸ hC)), hAux.2.1]
        exact hInv.corruptSenderIdle s1 hC ot1
      corruptRecvIdle := fun s1 hC ot1 => by
        rw [hAux.1, hAux.2.2.1, hAux.2.2.2.1]; exact hInv.corruptRecvIdle s1 hC ot1
      outOfRangeIdle := fun s1 ot1 hge => by
        have ho := hInv.outOfRangeIdle s1 ot1 hge
        rw [hPhNe s1 ot1 (Or.inr (by omega)), hAux.1, hAux.2.1, hAux.2.2.1,
          hId.2.2.1 s1 ot1 (Or.inr (by omega)), hAux.2.2.2.1]; exact ho }

/-! ### Sender phases `coinOpen`, `auditVerify`, `waitDelta`, `openAlign`, `verifyZ`,
  `verifyCirc` -/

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
    let sim' := s4.setSender sender otId next
    let tr' := updateTrackSenderStep C (cap κ) κ sender otId sim sim' (track sender otId)
    ((1 - sender) ∈ C → escapeRecv κ tr' = false) →
    GoodInv C cap otCap κ sim' ideal (track.set sender otId tr') := by
  intro j k cBit s4 d' next sim' tr' hNoEsc
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hS0.idxBounds
  have hdec := decodePair_lt hidx
  have hpEq : pairIdx κ j k = idx := pairIdx_decodePair κ idx
  have hCoin0 : (track sender otId).sOpenedCoin = idx := by simpa [hph] using hS0.sOpenedCoinEq
  have hAl0 : (track sender otId).sOpenedAlign = 1 := by simpa [hph] using hS0.sOpenedAlignEq
  have hE0 : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  have hCRIdx : d.cRBits idx = (track sender otId).sCR idx :=
    hT0.2.1 idx (by simp [hph, SimSenderPhase.stage, hidx])
  have hRotLt : rotIdx κ j k cBit < 2 * numPairs κ := by
    simpa [numRots] using rotIdx_lt hdec.1 hdec.2 cBit
  have hCSNe0 : [a0Slot (cap κ) κ otId j k cBit] ≠ [cSSlot (cap κ) κ otId j k] := fun h => by
    have h1 := (List.cons.inj h).1; unfold a0Slot cSSlot at h1; omega
  have hCSNe1 : [a1Slot (cap κ) κ otId j k cBit] ≠ [cSSlot (cap κ) κ otId j k] := fun h => by
    have h1 := (List.cons.inj h).1; unfold a1Slot cSSlot at h1; omega
  have h01Ne : [a1Slot (cap κ) κ otId j k cBit] ≠ [a0Slot (cap κ) κ otId j k cBit] := fun h => by
    have h1 := (List.cons.inj h).1; unfold a1Slot a0Slot at h1; omega
  let op' := Function.update (Function.update (Function.update
    (sim.simHCom.hcom.bank sender).opened [cSSlot (cap κ) κ otId j k] (some cS))
    [a0Slot (cap κ) κ otId j k cBit] (some a0)) [a1Slot (cap κ) κ otId j k cBit] (some a1)
  have hOpNeLen1 : ∀ l : List ℕ, l.length ≠ 1 → op' l = (sim.simHCom.hcom.bank sender).opened l :=
    fun l hlen => by
      have hne : ∀ x, l ≠ [x] := fun x h => hlen (by rw [h]; rfl)
      simp only [op', Function.update_of_ne (hne _)]
  have hBankSelf : sim'.simHCom.hcom.bank sender =
      { sim.simHCom.hcom.bank sender with opened := op' } := by
    simp [sim', s4, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
      hS3Aux.1, op']
  have hBankOther : ∀ q ≠ sender,
      sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q := fun q hq => by
    simp [sim', s4, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
      hS3Aux.1, Function.update_of_ne hq]
  have hOpCS : op' [cSSlot (cap κ) κ otId j k] = some cS := by
    simp only [op', Function.update_of_ne hCSNe1.symm, Function.update_of_ne hCSNe0.symm,
      Function.update_self]
  have hOpA0 : op' [a0Slot (cap κ) κ otId j k cBit] = some a0 := by
    simp only [op', Function.update_of_ne h01Ne.symm, Function.update_self]
  have hOpA1 : op' [a1Slot (cap κ) κ otId j k cBit] = some a1 := by
    simp only [op', Function.update_self]
  have hRng : ∀ l, (l = [cSSlot (cap κ) κ otId j k] ∨ l = [a0Slot (cap κ) κ otId j k cBit] ∨
      l = [a1Slot (cap κ) κ otId j k cBit]) →
      ∀ x ∈ l,
        x < cap κ ∨ (otBase (cap κ) κ otId ≤ x ∧ x < otBase (cap κ) κ otId + 5 * numPairs κ) := by
    intro l hl x hx
    rcases hl with rfl | rfl | rfl <;> simp only [List.mem_singleton] at hx <;> subst hx
    · exact Or.inr ⟨by unfold cSSlot; omega, by unfold cSSlot; rw [hpEq]; omega⟩
    · exact Or.inr ⟨by unfold a0Slot; omega, by unfold a0Slot; omega⟩
    · exact Or.inr ⟨by unfold a1Slot; omega, by unfold a1Slot; omega⟩
  have hTrDef : tr' =
      let tr1 : SlotTrack := { track sender otId with
        sCS := Function.update (track sender otId).sCS idx cS, sOpenedCoin := idx + 1 }
      if (1 - sender) ∈ C then
        let rBank := sim.simHCom.hcom.bank (1 - sender)
        let bAud := (rBank.bits (bSlot (cap κ) κ otId j k cBit)).getD false
        let yAud := (rBank.bits (ySlot (cap κ) κ otId j k cBit)).getD false
        let aAud := (s3.simABits sender otId (rotIdx κ j k cBit) bAud).getD false
        let bSurv := (rBank.bits (bSlot (cap κ) κ otId j k (!cBit))).getD false
        let ySurv := (rBank.bits (ySlot (cap κ) κ otId j k (!cBit))).getD false
        let aSurv := (s3.simABits sender otId (rotIdx κ j k (!cBit)) bSurv).getD false
        { tr1 with
          rFailedAny := tr1.rFailedAny || (yAud != aAud)
          rBadBlock :=
            if ySurv != aSurv then Function.update tr1.rBadBlock j true else tr1.rBadBlock
          pivot := if (tr1.pivot j).isNone &&
            recvSideSafe sim (cap κ) κ sender otId j k (!cBit) then
            Function.update tr1.pivot j (some k) else tr1.pivot }
      else tr1 := by
    have hOpCS' : op' [cSSlot (cap κ) κ otId (idx / privRep κ) (idx % privRep κ)] = some cS := hOpCS
    dsimp only [tr', updateTrackSenderStep]; rw [hph, hBankSelf]
    simp only [hOpCS', Option.getD_some]; rfl
  have hTrCS : tr'.sCS = Function.update (track sender otId).sCS idx cS := by
    rw [hTrDef]; split_ifs <;> rfl
  have hTrOpen : tr'.sOpenedCoin = idx + 1 := by
    rw [hTrDef]; split_ifs <;> rfl
  have hTrFields : tr'.sCR = (track sender otId).sCR ∧ tr'.sDelta = (track sender otId).sDelta ∧
      tr'.sOpenedAlign = 1 ∧ tr'.sOpenedE = false ∧
      tr'.sAlign0 = (track sender otId).sAlign0 ∧ tr'.sAlign1 = (track sender otId).sAlign1 := by
    rw [hTrDef]; split_ifs <;> exact ⟨rfl, rfl, hAl0, hE0, rfl, rfl⟩
  have hTrR : tr'.rCoinSent = (track sender otId).rCoinSent ∧
      tr'.rAudited = (track sender otId).rAudited ∧
      tr'.rOpenedDelta = (track sender otId).rOpenedDelta ∧
      tr'.rOpenedD = (track sender otId).rOpenedD ∧
      tr'.rAudSide = (track sender otId).rAudSide ∧ tr'.rAudB = (track sender otId).rAudB ∧
      tr'.rDelta = (track sender otId).rDelta ∧ tr'.rAlign0 = (track sender otId).rAlign0 ∧
      tr'.rAlign1 = (track sender otId).rAlign1 ∧ tr'.rDBit = (track sender otId).rDBit := by
    rw [hTrDef]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hABOtherPair : ∀ p' < idx, ∀ side' β,
      s3.simABits sender otId (rotIdx κ (p' / privRep κ) (p' % privRep κ) side') β =
      sim.simABits sender otId (rotIdx κ (p' / privRep κ) (p' % privRep κ) side') β := by
    intro p' hp' side' β
    by_contra hne
    obtain ⟨_, _, hr | ⟨_, hr, _⟩⟩ := hAB_dom _ _ _ _ hne <;>
    · have hdiv := congrArg (· / 2) hr; simp only [rotIdx_div2, pairIdx_div_mod] at hdiv; omega
  have hFOTEq : sim'.simFOT = sim.simFOT := hS3Aux.2.1
  have hRecvEq : sim'.simRecv = sim.simRecv := hS3Aux.2.2.2.1
  have hSAnnEq : sim'.simSenderAnn = sim.simSenderAnn := hS3Aux.2.2.2.2.1
  have hCREq : sim'.simSentCoinR = sim.simSentCoinR := hS3Aux.2.2.2.2.2.2
  have hABEq : sim'.simABits = s3.simABits := rfl
  have hPhNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → sim'.simSender s1 ot1 = sim.simSender s1 ot1 :=
    fun s1 ot1 hne => by
      rw [setSender_ne s4 sender s1 otId ot1 next hne]
      exact congrFun (congrFun hS3Aux.2.2.1 s1) ot1
  refine goodInv_sender_openStep hInv hs hot (next := next) (tr' := tr') (op' := op')
    (by simp [hph]) (by dsimp only [next]; split_ifs <;> simp)
    (by simp [sim', ComOTSimState.setSender]) hPhNe
    (by rw [hph]; dsimp only [next]; split_ifs <;> rfl)
    (by rw [hph]; dsimp only [next]; split_ifs <;> rfl)
    ⟨hRecvEq, hSAnnEq, hS3Aux.2.2.2.2.2.1, hCREq, hFOTEq,
      by simp [sim', s4, ComOTSimState.setSender, ComOTSimState.openSlot,
        ComOTSimState.setBank, hS3Aux.1]⟩
    hBankSelf hBankOther
    (fun l hl => by
      have hne : ∀ l0, (l0 = [cSSlot (cap κ) κ otId j k] ∨ l0 = [a0Slot (cap κ) κ otId j k cBit] ∨
          l0 = [a1Slot (cap κ) κ otId j k cBit]) → l ≠ l0 := fun l0 hl0 hEq => by
        subst hEq; simp only [List.all_eq_true, decide_eq_true_eq] at hl
        rcases hl0 with rfl | rfl | rfl
        · have := hl _ (List.mem_singleton_self _); unfold cSSlot otBase at this; omega
        · have := hl _ (List.mem_singleton_self _); unfold a0Slot otBase at this; omega
        · have := hl _ (List.mem_singleton_self _); unfold a1Slot otBase at this; omega
      simp only [op', Function.update_of_ne (hne _ (Or.inr (Or.inr rfl))),
        Function.update_of_ne (hne _ (Or.inr (Or.inl rfl))),
        Function.update_of_ne (hne _ (Or.inl rfl))])
    (fun l hl => by
      dsimp only [op']
      by_cases h1 : l = [a1Slot (cap κ) κ otId j k cBit]
      · simp [h1]
      · rw [Function.update_of_ne h1]
        by_cases h0 : l = [a0Slot (cap κ) κ otId j k cBit]
        · simp [h0]
        · rw [Function.update_of_ne h0]
          by_cases hc : l = [cSSlot (cap κ) κ otId j k]
          · simp [hc]
          · rw [Function.update_of_ne hc]; exact hl)
    (fun ot' hne l hSnd => by
      simp only [op',
        Function.update_of_ne (isSenderList_ne_of_range (hRng _ (Or.inr (Or.inr rfl))) hSnd
          hne.symm),
        Function.update_of_ne (isSenderList_ne_of_range (hRng _ (Or.inr (Or.inl rfl))) hSnd
          hne.symm),
        Function.update_of_ne (isSenderList_ne_of_range (hRng _ (Or.inl rfl)) hSnd hne.symm)])
    (fun ot' l hRec => by
      simp only [op',
        Function.update_of_ne (isRecvList_ne_of_senderRange (hRng _ (Or.inr (Or.inr rfl))) hRec),
        Function.update_of_ne (isRecvList_ne_of_senderRange (hRng _ (Or.inr (Or.inl rfl))) hRec),
        Function.update_of_ne (isRecvList_ne_of_senderRange (hRng _ (Or.inl rfl)) hRec)])
    (fun s1 ot1 hne => funext fun r1 => funext fun b1 => by
      by_contra hDiff
      obtain ⟨rfl, rfl, _⟩ := hAB_dom s1 ot1 r1 b1 hDiff; exact hne.elim (· rfl) (· rfl))
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ => rfl⟩ ?fot ?slot ?rtrack
  case fot =>
    refine
      { hInv.fotRel with
        delNotAborted := fun d' sid' h =>
          by rw [hFOTEq] at h ⊢; exact hInv.fotRel.delNotAborted d' sid' h
        delHasBoth := fun d' sid' h => by rw [hFOTEq] at h ⊢; exact hInv.fotRel.delHasBoth d' sid' h
        honestSenderInRange := fun d' hd' sid' h1 h2 h3 hab => by
          rw [hFOTEq]
          by_cases hEq : d' = sender ∧ sid'.otId = otId
          · rcases hEq with ⟨rfl, h2'⟩
            have hRot : senderRotLim κ next = numRots κ := by dsimp only [next]; split_ifs <;> rfl
            simp only [sim', ComOTSimState.setSender, h2', Function.update_self, hRot]
            have hOld := hInv.fotRel.honestSenderInRange d' hd' sid' h1 h2 h3 (by simp [h2', hph])
            rw [h2', hph] at hOld; dsimp only [senderRotLim] at hOld; exact hOld
          · rw [hPhNe _ _ (not_and_or.mp hEq)] at hab ⊢
            exact hInv.fotRel.honestSenderInRange d' hd' sid' h1 h2 h3 hab
        honestSenderOutOfRange := fun d' hd' sid' h => by
          rw [hFOTEq]; exact hInv.fotRel.honestSenderOutOfRange d' hd' sid' h
        honestRecvInRange := fun d' hd' sid' h1 h2 h3 hab => by
          rw [hRecvEq] at hab; rw [hFOTEq, hRecvEq]
          exact hInv.fotRel.honestRecvInRange d' hd' sid' h1 h2 h3 hab
        honestRecvOutOfRange := fun d' hd' sid' h => by
          rw [hFOTEq]; exact hInv.fotRel.honestRecvOutOfRange d' hd' sid' h
        corruptRecvDeliveredABit := fun d' hd' hC' sid' h1 h2 h3 msgs β hDel hSM hRC => by
          rw [hFOTEq] at hDel hSM hRC
          have hOld := hInv.fotRel.corruptRecvDeliveredABit d' hd' hC' sid' h1 h2 h3 msgs β
            hDel hSM hRC
          rw [hABEq, hAB_ext _ _ _ _ (by simp [hOld])]; exact hOld
        simABitsKnown := fun d' hd' ot' hot' j' hj' k' hk' side' β hSome => by
          by_cases hEq : d' = sender ∧ ot' = otId
          · rcases hEq with ⟨rfl, rfl⟩
            by_cases hSame : s3.simABits d' ot' (rotIdx κ j' k' side') β =
                sim.simABits d' ot' (rotIdx κ j' k' side') β
            · rw [hABEq, hSame] at hSome
              rcases hInv.fotRel.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β hSome with
                ⟨hC', hRC⟩ | ⟨h2, h3⟩
              · exact Or.inl ⟨hC', by rw [hFOTEq]; exact hRC⟩
              · rw [hCoin0] at h2
                refine Or.inr ⟨by simp only [MidTrack.set, Function.update_self, hTrOpen]; omega,
                  ?_⟩
                simp only [MidTrack.set, Function.update_self, hTrCS, hTrFields.1]
                update_simp
                exact h3.imp id fun ⟨hC', hSide, hβ⟩ =>
                  ⟨hC', hSide, by rw [hBankOther (1 - d') (by omega)]; exact hβ⟩
            · obtain ⟨_, _, hr | ⟨hC', hr, hβ⟩⟩ := hAB_dom _ _ _ _ hSame
              · have hp' : pairIdx κ j' k' = idx := by
                  have hd := congrArg (· / 2) hr; simpa [rotIdx_div2, pairIdx_div_mod] using hd
                have hs' : side' = cBit := by
                  have hm := congrArg (· % 2) hr
                  dsimp only [cBit]
                  cases side' <;> cases hcb : cS ^^ d.cRBits idx <;> simp [rotIdx, hcb] at hm ⊢
                refine Or.inr ⟨by simp only [MidTrack.set, Function.update_self, hTrOpen]; omega,
                  Or.inl ?_⟩
                simp only [MidTrack.set, Function.update_self, hTrCS, hTrFields.1, hp',
                  Function.update_self, ← hCRIdx, hs', cBit]
              · have hp' : pairIdx κ j' k' = idx := by
                  have hd := congrArg (· / 2) hr; simpa [rotIdx_div2, pairIdx_div_mod] using hd
                have hs' : side' = !cBit := by
                  have hm := congrArg (· % 2) hr
                  dsimp only [cBit]
                  cases side' <;> cases hcb : cS ^^ d.cRBits idx <;> simp [rotIdx, hcb] at hm ⊢
                have hjk : j' = j ∧ k' = k := by
                  have h1 := congrArg (decodePair κ) hp'; rw [decodePair_pairIdx hk'] at h1
                  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
                refine Or.inr ⟨by simp only [MidTrack.set, Function.update_self, hTrOpen]; omega,
                  Or.inr ⟨hC', ?_, ?_⟩⟩
                · simp only [MidTrack.set, Function.update_self, hTrCS, hTrFields.1, hp',
                    Function.update_self, ← hCRIdx, hs', cBit]
                · rw [hBankOther (1 - d') (show 1 - d' ≠ d' by omega), hjk.1, hjk.2, hs']; exact hβ
          · have hOld : s3.simABits d' ot' (rotIdx κ j' k' side') β =
                sim.simABits d' ot' (rotIdx κ j' k' side') β := by
              by_contra hDiff; obtain ⟨rfl, rfl, _⟩ := hAB_dom _ _ _ _ hDiff; exact hEq ⟨rfl, rfl⟩
            rw [hABEq, hOld] at hSome
            rw [MidTrack.set_ne track sender d' otId ot' tr' (not_and_or.mp hEq), hFOTEq]
            rcases hInv.fotRel.simABitsKnown d' hd' ot' hot' j' hj' k' hk' side' β hSome with
              h1 | ⟨h2, h3⟩
            · exact Or.inl h1
            · refine Or.inr ⟨h2, h3.imp id fun ⟨hC', hSide, hβ⟩ => ⟨hC', hSide, ?_⟩⟩
              rw [hBankOther (1 - d') (fun h => hs (h ▸ hC'))]; exact hβ }
  case slot =>
    have hTrSelf : (track.set sender otId tr') sender otId = tr' := by simp [MidTrack.set]
    have hAnnSome := hS0.annSome_of_ne_idle (by simp [hph])
    have hDoneF := hS0.notDelivered_of_ne_done (fun _ _ => by simp [hph])
    have hAbF := hS0.notAborted_of_ne_aborted (by simp [hph])
    have hNextNotDone : ∀ sc sl, next ≠ .done sc sl := fun _ _ => by
      dsimp only [next]; split_ifs <;> simp
    have hNextNotAb : next ≠ .aborted := by dsimp only [next]; split_ifs <;> simp
    have hNextNotIdle : next ≠ .idle := by dsimp only [next]; split_ifs <;> simp
    have hNextNotWF : ∀ d1 sc e0 e1, next ≠ .waitFinal d1 sc e0 e1 := fun _ _ _ _ => by
      dsimp only [next]; split_ifs <;> simp
    have hRB := hBankOther (1 - sender) (show 1 - sender ≠ sender by omega)
    refine
      { annMatch := fun sub h => by rw [hSAnnEq] at h; exact hS0.annMatch sub h
        idealSubValid := hS0.idealSubValid
        idleIff := by
          rw [hSAnnEq]
          simp only [sim', ComOTSimState.setSender, Function.update_self, hNextNotIdle, false_iff]
          exact hAnnSome
        dataSub := fun d1 hd1 => by
          simp only [sim', ComOTSimState.setSender, Function.update_self] at hd1
          have hdEq : d1 = d' := by
            dsimp only [next] at hd1
            split_ifs at hd1 <;> simpa [SimSenderPhase.data?] using hd1.symm
          subst hdEq; exact hS0.dataSub d (by simp [hph, SimSenderPhase.data?])
        doneIff := fun sc sl => by simp [sim', ComOTSimState.setSender, hNextNotDone sc sl, hDoneF]
        delHasSub := hS0.delHasSub
        abortedIff := by simp [sim', ComOTSimState.setSender, hNextNotAb, hAbF]
        notBothDoneAborted := hS0.notBothDoneAborted
        idxBounds := by
          simp only [sim', ComOTSimState.setSender, Function.update_self]
          dsimp only [next]; split_ifs with hlt
          · exact hlt
          · exact numPairs_pos κ
        sOpenedCoinEq := by
          simp only [sim', ComOTSimState.setSender, Function.update_self, hTrSelf, hTrOpen]
          dsimp only [next]; split_ifs with hlt <;> [rfl; omega]
        sOpenedAlignEq := by
          dsimp only [sim', next, ComOTSimState.setSender]
          rw [Function.update_self, Function.update_self, hTrSelf]
          split_ifs <;> exact hTrFields.2.2.1
        sOpenedEEq := by
          dsimp only [sim', next, ComOTSimState.setSender]
          rw [Function.update_self, Function.update_self, hTrSelf]
          split_ifs <;> exact hTrFields.2.2.2.1
        sAlignZero := by
          rw [hTrSelf, hTrFields.2.2.2.2.1, hTrFields.2.2.2.2.2]; exact hS0.sAlignZero
        trackDataMatch := fun d1 hd1 => by
          simp only [sim', ComOTSimState.setSender, Function.update_self] at hd1
          have hdEq : d1 = d' := by
            dsimp only [next] at hd1
            split_ifs at hd1 <;> simpa [SimSenderPhase.data?] using hd1.symm
          subst hdEq; rw [hTrSelf]
          refine ⟨fun p hp => by
              rw [hTrOpen] at hp; rw [hTrCS]
              by_cases hpe : p = idx
              · subst p; simp [d']
              · simp only [d', Function.update_of_ne hpe]; exact hT0.1 p (by omega),
            fun p hp => by
              simp only [sim', ComOTSimState.setSender, Function.update_self] at hp
              have hlt : p < numPairs κ := by
                dsimp only [next] at hp; split_ifs at hp <;> exact hp.2
              rw [hTrFields.1]; exact hT0.2.1 p (by simp [hph, SimSenderPhase.stage, hlt]),
            fun _ h => by
              simp only [sim', ComOTSimState.setSender, Function.update_self] at h
              dsimp only [next] at h; split_ifs at h <;> simp [SimSenderPhase.stage] at h,
            hT0.2.2.2.1, hT0.2.2.2.2.1, by rw [hTrFields.2.2.2.2.1]; exact hS0.sAlignZero.1,
            by rw [hTrFields.2.2.2.2.2]; exact hS0.sAlignZero.2,
            fun _ _ h => by rw [hTrFields.2.2.1] at h; omega⟩
        waitFinalMatch := fun d1 sc e0 e1 h => by
          simp only [sim', ComOTSimState.setSender, Function.update_self] at h
          exact absurd h (hNextNotWF d1 sc e0 e1)
        noEscapeRecv := fun hC => by rw [hTrSelf]; exact hNoEsc hC
        afterWaitRecvRot := fun hC j' hj' k' hk' side' _ => by
          rw [hRB]; exact hS0.afterWaitRecvRot hC j' hj' k' hk' side'
            (Or.inl (by simp [hph, SimSenderPhase.stage]))
        rFailedAnyWitness := fun hC hF => by
          rw [hTrSelf] at hF ⊢; rw [hTrDef] at hF; simp only [hC, ↓reduceIte] at hF
          simp only [Bool.or_eq_true, bne_iff_ne] at hF
          rcases hF with hOld | hNew
          · obtain ⟨p', hp', hNe⟩ := hS0.rFailedAnyWitness hC hOld
            rw [hCoin0] at hp'
            refine ⟨p', by rw [hTrOpen]; omega, ?_⟩
            dsimp only
            rw [hTrCS, hTrFields.1, Function.update_of_ne (show p' ≠ idx by omega), hRB]
            rw [hABEq, hABOtherPair p' hp']
            exact hNe
          · refine ⟨idx, by rw [hTrOpen]; omega, ?_⟩
            dsimp only
            rw [hTrCS, hTrFields.1, Function.update_self, ← hCRIdx, hRB, hABEq]
            intro hEq
            have : (s3.simABits sender otId (rotIdx κ j k cBit)
                (((sim.simHCom.hcom.bank (1 - sender)).bits (bSlot (cap κ) κ otId j k cBit)).getD
                  false)).getD false =
                ((sim.simHCom.hcom.bank (1 - sender)).bits (ySlot (cap κ) κ otId j k cBit)).getD
                  false := by rw [hEq]; rfl
            exact hNew this.symm
        corruptRecvDeltaOpened := fun _ hP => by
          rw [hTrSelf, hTrFields.2.2.1, hTrFields.2.2.2.1] at hP; rcases hP with h | h <;> simp at h
        pivotValid := fun hC j' hj' k' hk' => by
          rw [hTrSelf] at hk' ⊢; rw [hTrDef] at hk'; simp only [hC, ↓reduceIte] at hk'
          split_ifs at hk' with hNew
          · by_cases hjEq : j' = j
            · subst hjEq; simp only [Function.update_self, Option.some.injEq] at hk'; subst hk'
              refine ⟨hdec.2, by rw [hTrOpen, hpEq]; omega, ?_⟩
              simp only [trSurv, hTrCS, hTrFields.1, hpEq, Function.update_self, ← hCRIdx,
                recvSideSafe, hRB, hFOTEq]
              exact (Bool.and_eq_true _ _).mp hNew |>.2
            · simp only [Function.update_of_ne hjEq] at hk'
              obtain ⟨hkLt, hpLt, hSafe⟩ := hS0.pivotValid hC j' hj' k' hk'
              rw [hCoin0] at hpLt
              refine ⟨hkLt, by rw [hTrOpen]; omega, ?_⟩
              simp only [trSurv, hTrCS, hTrFields.1,
                Function.update_of_ne (show pairIdx κ j' k' ≠ idx by omega),
                recvSideSafe, hRB, hFOTEq]
              exact hSafe
          · obtain ⟨hkLt, hpLt, hSafe⟩ := hS0.pivotValid hC j' hj' k' hk'
            rw [hCoin0] at hpLt
            refine ⟨hkLt, by rw [hTrOpen]; omega, ?_⟩
            simp only [trSurv, hTrCS, hTrFields.1,
              Function.update_of_ne (show pairIdx κ j' k' ≠ idx by omega),
              recvSideSafe, hRB, hFOTEq]
            exact hSafe
        corruptRecvCoinOpenTrack := fun hC p' hp' => by
          rw [hTrSelf, hTrOpen] at hp'; rw [hTrSelf, hRB, hABEq]
          have hFailOld : tr'.rFailedAny = false → (track sender otId).rFailedAny = false := by
            intro h; rw [hTrDef] at h; simp only [hC, ↓reduceIte, Bool.or_eq_false_iff] at h
            exact h.1
          have hBadOld : ∀ jj,
              tr'.rBadBlock jj = false → (track sender otId).rBadBlock jj = false := by
            intro jj h; rw [hTrDef] at h; simp only [hC, ↓reduceIte] at h
            split_ifs at h with hne
            · by_cases hje : jj = j
              · subst hje; simp at h
              · rwa [Function.update_of_ne hje] at h
            · exact h
          by_cases hpe : p' = idx
          · subst p'; dsimp only
            rw [hTrCS, hTrFields.1, Function.update_self, ← hCRIdx]
            have hA0 : s3.simABits sender otId (rotIdx κ (idx / privRep κ) (idx % privRep κ)
                (cS ^^ d.cRBits idx)) false = some a0 := hAB_a0
            have hA1 : s3.simABits sender otId (rotIdx κ (idx / privRep κ) (idx % privRep κ)
                (cS ^^ d.cRBits idx)) true = some a1 := hAB_a1
            have hSv : (s3.simABits sender otId (rotIdx κ (idx / privRep κ) (idx % privRep κ)
                (!(cS ^^ d.cRBits idx)))
                (((sim.simHCom.hcom.bank (1 - sender)).bits (bSlot (cap κ) κ otId (idx / privRep κ)
                  (idx % privRep κ) (!(cS ^^ d.cRBits idx)))).getD false)).isSome = true :=
                    hAB_surv hC
            have hAudSome : ∀ b, (s3.simABits sender otId
                (rotIdx κ (idx / privRep κ) (idx % privRep κ) (cS ^^ d.cRBits idx)) b).isSome =
                  true := by
              intro b; cases b <;> simp [hA0, hA1]
            refine ⟨by rw [hA0]; rfl, by rw [hA1]; rfl, hSv, fun hNF => ?_, fun hNB => ?_⟩
            · rw [hTrDef] at hNF; simp only [hC, ↓reduceIte] at hNF
              have hEq : ((sim.simHCom.hcom.bank (1 - sender)).bits
                  (ySlot (cap κ) κ otId (idx / privRep κ) (idx % privRep κ) cBit)).getD false =
                  (s3.simABits sender otId (rotIdx κ (idx / privRep κ) (idx % privRep κ) cBit)
                    (((sim.simHCom.hcom.bank (1 - sender)).bits
                      (bSlot (cap κ) κ otId (idx / privRep κ) (idx % privRep κ) cBit)).getD
                        false)).getD
                    false := by
                simpa [Bool.or_eq_false_iff, bne_eq_false_iff_eq] using
                  ((Bool.or_eq_false_iff.mp hNF).2)
              obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hAudSome _)
              rw [hw]; congr 1; rw [hw, Option.getD_some] at hEq; exact hEq.symm
            · rw [hTrDef] at hNB; simp only [hC, ↓reduceIte] at hNB
              have hEq : ((sim.simHCom.hcom.bank (1 - sender)).bits
                  (ySlot (cap κ) κ otId (idx / privRep κ) (idx % privRep κ) (!cBit))).getD false =
                  (s3.simABits sender otId (rotIdx κ (idx / privRep κ) (idx % privRep κ) (!cBit))
                    (((sim.simHCom.hcom.bank (1 - sender)).bits
                      (bSlot (cap κ) κ otId (idx / privRep κ) (idx % privRep κ) (!cBit))).getD
                      false)).getD false := by
                by_contra hne
                have hneB : (((sim.simHCom.hcom.bank (1 - sender)).bits
                    (ySlot (cap κ) κ otId (idx / privRep κ) (idx % privRep κ) (!cBit))).getD false
                      !=
                    (s3.simABits sender otId (rotIdx κ (idx / privRep κ) (idx % privRep κ) (!cBit))
                      (((sim.simHCom.hcom.bank (1 - sender)).bits
                        (bSlot (cap κ) κ otId (idx / privRep κ) (idx % privRep κ) (!cBit))).getD
                        false)).getD false) = true := bne_iff_ne.mpr hne
                change (if _ = true then Function.update (track sender otId).rBadBlock j true
                  else (track sender otId).rBadBlock) j = false at hNB
                rw [ite_eq_left hneB, Function.update_self] at hNB; cases hNB
              obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hSv
              rw [hw]; congr 1; rw [hw, Option.getD_some] at hEq; exact hEq.symm
          · have hOld := hS0.corruptRecvCoinOpenTrack hC p' (by rw [hCoin0]; omega)
            dsimp only
            rw [hTrCS, hTrFields.1, Function.update_of_ne hpe]
            simp only [hABOtherPair p' (by omega)]
            exact ⟨hOld.1, hOld.2.1, hOld.2.2.1, fun hNF => hOld.2.2.2.1 (hFailOld hNF),
              fun hNB => hOld.2.2.2.2 (hBadOld _ hNB)⟩
        corruptRecvAudPassed := fun _ _ _ h => by
          simp only [sim', ComOTSimState.setSender, Function.update_self] at h
          dsimp only [next] at h; split_ifs at h <;> simp [SimSenderPhase.stage] at h
        corruptRecvNoFailAfterAudit := fun _ h => by
          simp only [sim', ComOTSimState.setSender, Function.update_self] at h
          dsimp only [next] at h; split_ifs at h <;> simp [SimSenderPhase.stage] at h
        corruptRecvVerZ := fun _ _ _ _ hj => by
          simp only [sim', ComOTSimState.setSender, Function.update_self] at hj
          dsimp only [next] at hj; split_ifs at hj <;> simp [senderVerZLim] at hj
        corruptRecvAlignMatch := fun _ _ _ _ _ h => by
          rw [hTrSelf, hTrFields.2.2.1] at h; omega
        corruptRecvVerCirc := fun _ _ _ _ _ hj => by
          simp only [sim', ComOTSimState.setSender, Function.update_self] at hj
          dsimp only [next] at hj; split_ifs at hj <;> simp [senderVerCircLim] at hj
        corruptRecvNoEarlySub := fun hC _ =>
          hS0.corruptRecvNoEarlySub hC (by simp [hph, SimSenderPhase.stage])
        honestAudOpened := fun hNC p' hp' => by
          rw [hTrSelf, hTrOpen] at hp'; rw [hTrSelf, hBankSelf, hABEq]; dsimp only
          by_cases hpe : p' = idx
          · subst p'; rw [hTrCS, hTrFields.1, Function.update_self, ← hCRIdx]
            exact ⟨hOpCS, ⟨a0, hAB_a0, hOpA0⟩, ⟨a1, hAB_a1, hOpA1⟩⟩
          · rw [hTrCS, hTrFields.1, Function.update_of_ne hpe]
            have hdec' := decodePair_lt (by omega : p' < numPairs κ)
            have hOld := hS0.honestAudOpened hNC p' (by rw [hCoin0]; omega)
            have hneC : [cSSlot (cap κ) κ otId (p' / privRep κ) (p' % privRep κ)] ≠
                [cSSlot (cap κ) κ otId j k] := fun h => hpe (by
              have hi := cSSlot_inj hdec'.1 hdec'.2 hdec.1 hdec.2 (List.cons.inj h).1
              have := congrArg (fun q : ℕ × ℕ => pairIdx κ q.1 q.2) (Prod.ext hi.2.1 hi.2.2)
              simpa [pairIdx_div_mod] using this)
            have hneA0 : ∀ s' b' s2,
                [aSlot (cap κ) κ otId (p' / privRep κ) (p' % privRep κ) s' b'] ≠
                [a0Slot (cap κ) κ otId j k s2] := fun s' b' s2 h => hpe (by
              have hi := aSlot_inj (b2 := false) hdec'.1 hdec'.2 hdec.1 hdec.2 (List.cons.inj h).1
              have := congrArg (fun q : ℕ × ℕ => pairIdx κ q.1 q.2) (Prod.ext hi.2.1 hi.2.2.1)
              simpa [pairIdx_div_mod] using this)
            have hneA1 : ∀ s' b' s2,
                [aSlot (cap κ) κ otId (p' / privRep κ) (p' % privRep κ) s' b'] ≠
                [a1Slot (cap κ) κ otId j k s2] := fun s' b' s2 h => hpe (by
              have hi := aSlot_inj (b2 := true) hdec'.1 hdec'.2 hdec.1 hdec.2 (List.cons.inj h).1
              have := congrArg (fun q : ℕ × ℕ => pairIdx κ q.1 q.2) (Prod.ext hi.2.1 hi.2.2.1)
              simpa [pairIdx_div_mod] using this)
            have hneCA0 : ∀ s',
                [cSSlot (cap κ) κ otId (p' / privRep κ) (p' % privRep κ)] ≠
                [a0Slot (cap κ) κ otId j k s'] := fun s' h => by
              have h1 := (List.cons.inj h).1
              have hr : rotIdx κ j k s' < 2 * numPairs κ := by
                simpa [numRots] using rotIdx_lt hdec.1 hdec.2 s'
              unfold cSSlot a0Slot at h1; omega
            have hneCA1 : ∀ s',
                [cSSlot (cap κ) κ otId (p' / privRep κ) (p' % privRep κ)] ≠
                [a1Slot (cap κ) κ otId j k s'] := fun s' h => by
              have h1 := (List.cons.inj h).1
              have hr : rotIdx κ j k s' < 2 * numPairs κ := by
                simpa [numRots] using rotIdx_lt hdec.1 hdec.2 s'
              unfold cSSlot a1Slot at h1; omega
            have hneAC : ∀ s' b',
                [aSlot (cap κ) κ otId (p' / privRep κ) (p' % privRep κ) s' b'] ≠
                [cSSlot (cap κ) κ otId j k] := fun s' b' h => by
              have h1 := (List.cons.inj h).1
              have hr : rotIdx κ (p' / privRep κ) (p' % privRep κ) s' < 2 * numPairs κ := by
                simpa [numRots] using rotIdx_lt hdec'.1 hdec'.2 s'
              unfold cSSlot aSlot a0Slot a1Slot at h1; split_ifs at h1 <;> omega
            obtain ⟨h1, ⟨x0, h2a, h2b⟩, ⟨x1, h3a, h3b⟩⟩ := hOld
            refine ⟨by dsimp only [op']
                       rw [Function.update_of_ne (hneCA1 cBit),
                         Function.update_of_ne (hneCA0 cBit),
                         Function.update_of_ne hneC]; exact h1,
              ⟨x0, by rw [hABOtherPair p' (by omega)]; exact h2a,
                by dsimp only [op']
                   have h01 :=
                       hneA1 ((track sender otId).sCS p' ^^ (track sender otId).sCR p') false cBit
                   have h00 :=
                       hneA0 ((track sender otId).sCS p' ^^ (track sender otId).sCR p') false cBit
                   have h0c :=
                       hneAC ((track sender otId).sCS p' ^^ (track sender otId).sCR p') false
                   simp only [aSlot, Bool.false_eq_true, ↓reduceIte] at h01 h00 h0c
                   rw [Function.update_of_ne h01, Function.update_of_ne h00,
                     Function.update_of_ne h0c]; exact h2b⟩,
              ⟨x1, by rw [hABOtherPair p' (by omega)]; exact h3a,
                by dsimp only [op']
                   have h11 :=
                       hneA1 ((track sender otId).sCS p' ^^ (track sender otId).sCR p') true cBit
                   have h10 :=
                       hneA0 ((track sender otId).sCS p' ^^ (track sender otId).sCR p') true cBit
                   have h1c := hneAC ((track sender otId).sCS p' ^^ (track sender otId).sCR p') true
                   simp only [aSlot, ↓reduceIte] at h11 h10 h1c
                   rw [Function.update_of_ne h11, Function.update_of_ne h10,
                     Function.update_of_ne h1c]; exact h3b⟩⟩
        honestCSOpenDom := fun p' hp' v hv => by
          rw [hBankSelf] at hv; dsimp only at hv; rw [hTrSelf, hTrOpen, hTrCS]
          have hdec' := decodePair_lt hp'
          have hneCA0 : ∀ s',
              [cSSlot (cap κ) κ otId (p' / privRep κ) (p' % privRep κ)] ≠
              [a0Slot (cap κ) κ otId j k s'] := fun s' h => by
            have h1 := (List.cons.inj h).1
            have hr : rotIdx κ j k s' < 2 * numPairs κ := by
              simpa [numRots] using rotIdx_lt hdec.1 hdec.2 s'
            unfold cSSlot a0Slot at h1; omega
          have hneCA1 : ∀ s',
              [cSSlot (cap κ) κ otId (p' / privRep κ) (p' % privRep κ)] ≠
              [a1Slot (cap κ) κ otId j k s'] := fun s' h => by
            have h1 := (List.cons.inj h).1
            have hr : rotIdx κ j k s' < 2 * numPairs κ := by
              simpa [numRots] using rotIdx_lt hdec.1 hdec.2 s'
            unfold cSSlot a1Slot at h1; omega
          dsimp only [op'] at hv
          rw [Function.update_of_ne (hneCA1 cBit), Function.update_of_ne (hneCA0 cBit)] at hv
          by_cases hpe : p' = idx
          · subst p'
            change Function.update (sim.simHCom.hcom.bank sender).opened
              [cSSlot (cap κ) κ otId j k] (some cS) [cSSlot (cap κ) κ otId j k] = some v at hv
            rw [Function.update_self, Option.some.injEq] at hv
            exact ⟨by omega, by rw [Function.update_self, hv]⟩
          · have hneC : [cSSlot (cap κ) κ otId (p' / privRep κ) (p' % privRep κ)] ≠
                [cSSlot (cap κ) κ otId j k] := fun h => hpe (by
              have hi := cSSlot_inj hdec'.1 hdec'.2 hdec.1 hdec.2 (List.cons.inj h).1
              have := congrArg (fun q : ℕ × ℕ => pairIdx κ q.1 q.2) (Prod.ext hi.2.1 hi.2.2)
              simpa [pairIdx_div_mod] using this)
            rw [Function.update_of_ne hneC] at hv
            obtain ⟨h1, h2⟩ := hS0.honestCSOpenDom p' hp' v hv
            rw [hCoin0] at h1
            exact ⟨by omega, by rw [Function.update_of_ne hpe]; exact h2⟩
        honestCRSync := fun hNC p' hp' _ => by
          rw [hCREq, hTrSelf, hTrFields.1]
          exact hS0.honestCRSync hNC p' hp' (by simp [hph, SimSenderPhase.stage])
        noEarlyEOpen := fun surv0 delta0 br sl hsl _ => by
          rw [hBankSelf]; dsimp only
          have hpr := privRep_pos κ
          rw [hOpNeLen1 _ (by rw [eOpenList_length]; omega)]
          exact hS0.noEarlyEOpen surv0 delta0 br sl hsl (by simp [hph, SimSenderPhase.stage])
        honestEOpened := fun d1 sc e0 e1 h => by
          simp only [sim', ComOTSimState.setSender, Function.update_self] at h
          exact absurd h (hNextNotWF d1 sc e0 e1)
        honestAlignOpenDom := fun hNC surv delta br j' hj1 hj2 v hv => by
          rw [hBankSelf] at hv; dsimp only at hv; rw [hTrSelf]
          have hpr := privRep_pos κ
          rw [hOpNeLen1 _ (by rw [alignList_length]; omega)] at hv
          obtain ⟨h1, _⟩ := hS0.honestAlignOpenDom hNC surv delta br j' hj1 hj2 v hv; omega
        honestEOpenDom := fun hNC surv0 delta0 br sl hsl v hv => by
          rw [hBankSelf] at hv; dsimp only at hv
          have hpr := privRep_pos κ
          rw [hOpNeLen1 _ (by rw [eOpenList_length]; omega)] at hv
          obtain ⟨h1, _⟩ := hS0.honestEOpenDom hNC surv0 delta0 br sl hsl v hv
          simp [hE0] at h1 }
  case rtrack =>
    intro _; refine ⟨hTrR.1, hTrR.2.1, hTrR.2.2.1, hTrR.2.2.2.1, hTrR.2.2.2.2.1,
      hTrR.2.2.2.2.2.1, hTrR.2.2.2.2.2.2.1, hTrR.2.2.2.2.2.2.2.1, hTrR.2.2.2.2.2.2.2.2.1,
      hTrR.2.2.2.2.2.2.2.2.2, by omega, fun p hp =>
        ⟨by rw [hTrCS, Function.update_of_ne (by omega)], by rw [hTrFields.1]⟩,
      fun _ => hE0, ⟨by simp [hph, SimSenderPhase.stage], by simp [hph, SimSenderPhase.data?]⟩,
      fun surv delta br j' _ _ v hv => ?_⟩
    have hpr := privRep_pos κ
    rw [hOpNeLen1 _ (by rw [alignList_length]; omega)]; exact hv

/-! ### Shared late-sender phase helpers (`auditVerify`, `waitDelta`, `openAlign`, `verifyZ`,
`verifyCirc`) -/

/-- Reused `RecvSlotInv` preservation for late honest-sender pure phases where only `simSender`
and sender-side track fields (`sDelta`, `sAlign0/1`, `sOpenedAlign`) change. -/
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
      (track.set sender otId tr') := by
  have hTrSelf : (track.set sender otId tr') sender otId = tr' := by simp [MidTrack.set]
  exact
    { hR0 with
      rCoinSentEq := by dsimp only; rw [hTrSelf, hTr.1]; exact hR0.rCoinSentEq
      rAuditedEq := fun hNC => by dsimp only; rw [hTrSelf, hTr.2.1]; exact hR0.rAuditedEq hNC
      rOpenedDeltaEq := by dsimp only; rw [hTrSelf, hTr.2.2.1]; exact hR0.rOpenedDeltaEq
      rOpenedDEq := by dsimp only; rw [hTrSelf, hTr.2.2.2.1]; exact hR0.rOpenedDEq
      rAlignZero := by
        rw [hTrSelf, hTr.2.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.2.1]; exact hR0.rAlignZero
      sentCoinRDom := fun p => by rw [hTrSelf, hTr.1]; exact hR0.sentCoinRDom p
      trackDataMatch := fun d hd => by
        dsimp only; rw [hTrSelf]
        obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := hR0.trackDataMatch d hd
        exact ⟨by simpa [ComOTSimState.setSender, hTr.1] using t1,
          by simpa [ComOTSimState.setSender, hTr.1, hTr.2.2.2.2.1, hTr.2.2.2.2.2.1] using t2,
          by simpa [ComOTSimState.setSender, hTr.2.2.2.2.1] using t3,
          by simpa [ComOTSimState.setSender, hTr.2.2.1, hTr.2.2.2.2.2.2.1] using t4,
          by rw [hTr.2.2.2.2.2.2.2.1]; exact t5, by rw [hTr.2.2.2.2.2.2.2.2.1]; exact t6,
          fun j hj1 hj2 => by
            rw [hTr.2.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.2.1]; exact t7 j hj1 hj2,
          by simpa [ComOTSimState.setSender, hTr.2.2.2.2.2.2.2.2.2.1] using t8⟩
      noEscapeSend := fun hC => absurd hC hs
      afterRotRecv := fun j hj k hk side h => by
        rw [hTrSelf, hTr.1] at h; exact hR0.afterRotRecv j hj k hk side h
      afterWaitCoinS := fun hC => absurd hC hs, corruptSendCoinTrack := fun hC => absurd hC hs
      sFailedAnyWitness := fun hC => absurd hC hs, corruptSendAudPassed := fun hC => absurd hC hs
      corruptSendNoFailAfterAudit := fun hC => absurd hC hs
      corruptSenderNoEarlySub := fun hC => absurd hC hs
      honestPairSync := fun _ dR hdR pIdx hpIdx => by
        dsimp only; rw [hTrSelf, hTr.2.2.2.2.2.2.2.2.2.2.1, hTr.2.2.2.2.2.2.2.2.2.2.2.1,
          hTr.2.2.2.2.2.2.2.2.2.2.2.2.1]
        obtain ⟨dS0, hdS0⟩ := Option.isSome_iff_exists.mp hOld5.2
        obtain ⟨p1, p2, p3⟩ := hR0.honestPairSync hs dR hdR pIdx hpIdx
        exact ⟨p1, p2, fun _ _ _ => p3 dS0 hdS0 hOld5.1⟩
      rDeltaOpened := fun p hp => by
        rw [hTrSelf] at hp ⊢; rw [hTr.2.2.1] at hp; dsimp only
        rw [hTr.2.2.2.2.1, hTr.2.2.2.2.2.2.1]; exact hR0.rDeltaOpened p hp
      rDeltaOpenDom := fun j hj k hk side v hv => by
        dsimp only; rw [hTrSelf, hTr.2.2.1, hTr.2.2.2.2.1, hTr.2.2.2.2.2.2.1]
        exact hR0.rDeltaOpenDom j hj k hk side v hv
      rDBitOpened := fun hD d hd => by
        rw [hTrSelf] at hD ⊢; rw [hTr.2.2.2.1] at hD
        rw [hTr.2.2.2.2.2.2.2.2.2.1]; exact hR0.rDBitOpened hD d hd
      rDOpenDom := fun sc hsc v hv => by
        rw [hTrSelf, hTr.2.2.2.1, hTr.2.2.2.2.2.2.2.2.2.1]; exact hR0.rDOpenDom sc hsc v hv
      noEarlyFinalOpen := fun sOut sC e0 e1 hlt hSt => by
        rw [hTrSelf, hTr.2.2.2.2.2.2.2.2.2.2.2.2.2] at hSt
        exact hR0.noEarlyFinalOpen sOut sC e0 e1 hlt hSt }

/-- Non-dependent condition helpers for `SenderSlotInv.of_mid_step`. -/
private def senderDeltaCond (κ pIdx : ℕ) : SimSenderPhase → Prop
  | .waitDelta _ idx => pIdx < idx
  | ph => 8 ≤ ph.stage ∧ pIdx < numPairs κ

private def senderAudCond (pIdx : ℕ) : SimSenderPhase → Prop
  | .auditVerify _ idx => pIdx < idx
  | ph => 7 ≤ ph.stage ∧ ph ≠ .aborted

private def senderAlEq (κ : ℕ) (tr : SlotTrack) : SimSenderPhase → Prop
  | .auditVerify _ _ | .waitDelta _ _ => tr.sOpenedAlign = 1
  | .openAlign _ j => tr.sOpenedAlign = j
  | _ => tr.sOpenedAlign = majWidth κ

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
  have hOldNe : sim.simSender sender otId ≠ .idle ∧ sim.simSender sender otId ≠ .aborted ∧
      ∀ sc sl, sim.simSender sender otId ≠ .done sc sl := by
    cases h0 : sim.simSender sender otId <;>
      simp only [h0, SimSenderPhase.data?, SimSenderPhase.stage] at hOldData hOldStage ⊢ <;>
      first | (cases hOldData; done) | omega | exact ⟨by simp, by simp, fun _ _ => by simp⟩
  have hOldCoin : (track sender otId).sOpenedCoin = numPairs κ := by
    have hEq := hS0.sOpenedCoinEq
    cases h0 : sim.simSender sender otId <;>
      simp only [h0, SimSenderPhase.stage] at hEq hOldStage <;> first | exact hEq | omega
  have hOldE : (track sender otId).sOpenedE = false := by
    have hEq := hS0.sOpenedEEq
    cases h0 : sim.simSender sender otId <;>
      simp only [h0, SimSenderPhase.stage] at hEq hOldStage <;> first | exact hEq | omega
  have hNextNe : next ≠ .idle ∧ next ≠ .aborted ∧ (∀ sc sl, next ≠ .done sc sl) ∧
      ∀ d1 sc e0 e1, next ≠ .waitFinal d1 sc e0 e1 := by
    cases next <;>
      simp only [SimSenderPhase.data?, SimSenderPhase.stage] at hNextData hNextStage ⊢ <;>
      first | (cases hNextData; done) | omega |
        exact ⟨by simp, by simp, fun _ _ => by simp, fun _ _ _ _ => by simp⟩
  have hTrSelf : (track.set sender otId tr') sender otId = tr' := by simp [MidTrack.set]
  have hT0 := hS0.trackDataMatch d hOldData
  refine
    { annMatch := fun sub h => by rw [hAux.1] at h; exact hS0.annMatch sub h
      idealSubValid := hS0.idealSubValid
      idleIff := by rw [hPh', hAux.1]; simp [hNextNe.1, hS0.annSome_of_ne_idle hOldNe.1]
      dataSub := fun d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1; subst hd1
        have hSub := hS0.dataSub d hOldData; rwa [hSubEq.1, hSubEq.2.1, hSubEq.2.2.1]
      doneIff := fun sc sl => by
        rw [hPh']; simp [hNextNe.2.2.1 sc sl, hS0.notDelivered_of_ne_done hOldNe.2.2]
      delHasSub := hS0.delHasSub
      abortedIff := by rw [hPh']; simp [hNextNe.2.1, hS0.notAborted_of_ne_aborted hOldNe.2.1]
      notBothDoneAborted := hS0.notBothDoneAborted
      idxBounds := by rw [hPh']; cases next <;> exact hIdx
      sOpenedCoinEq := by
        rw [hPh', hTrSelf]
        cases next <;> simp only [SimSenderPhase.stage] at hNextStage ⊢ <;> omega
      sOpenedAlignEq := by
        rw [hPh', hTrSelf]
        cases next <;> simp only [SimSenderPhase.stage] at hNextStage ⊢ <;>
          first | omega | exact hAlEq
      sOpenedEEq := by
        rw [hPh', hTrSelf]
        cases next <;> simp only [SimSenderPhase.stage] at hNextStage ⊢ <;>
          first | omega | exact hTrKeep.2.1
      sAlignZero := by rw [hTrSelf]; exact ⟨hTrKeep.2.2.2.2.1, hTrKeep.2.2.2.2.2.1⟩
      trackDataMatch := fun d1 hd1 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1; subst hd1; rw [hPh', hTrSelf]
        refine ⟨fun p hp => by
            rw [hSubEq.2.2.2.1, hTrKeep.2.2.1]; exact hT0.1 p (by omega),
          fun p hp => by
            have hlt : p < numPairs κ := by
              cases next <;> simp only [SimSenderPhase.stage] at hNextStage hp <;> omega
            rw [hSubEq.2.2.2.2.1, hTrKeep.2.2.2.1]
            exact hT0.2.1 p (by cases h0 : sim.simSender sender otId <;>
              simp only [h0, SimSenderPhase.stage] at hOldStage ⊢ <;> omega),
          fun p hp => by
            rw [hAux.2.2.2.1]; exact hDelta p (by cases next <;> exact hp),
          hSubEq.2.2.2.2.2.1, hSubEq.2.2.2.2.2.2, hTrKeep.2.2.2.2.1, hTrKeep.2.2.2.2.2.1, hAlMatch⟩
      waitFinalMatch := fun d1 sc e0 e1 h => by
        rw [hPh'] at h; exact absurd h (hNextNe.2.2.2 d1 sc e0 e1)
      noEscapeRecv := fun hC => by
        rw [hTrSelf]
        have hEq : escapeRecv κ tr' = escapeRecv κ (track sender otId) := by
          simp only [escapeRecv, rBadCount, missingPivot, remFlip, hTrKeep.1, hOldCoin,
            hTrKeep.2.2.2.2.2.2.1, hTrKeep.2.2.2.2.2.2.2.1, hTrKeep.2.2.2.2.2.2.2.2]; rfl
        rw [hEq]; exact hS0.noEscapeRecv hC
      afterWaitRecvRot := fun hC j hj k hk side _ => by
        rw [hAux.2.2.2.1]
        exact hS0.afterWaitRecvRot hC j hj k hk side (Or.inr (by have := numPairs_pos κ; omega))
      rFailedAnyWitness := fun hC hF => by
        rw [hTrSelf, hTrKeep.2.2.2.2.2.2.1] at hF
        dsimp only
        rw [hTrSelf, hTrKeep.1, hTrKeep.2.2.1, hTrKeep.2.2.2.1, hAux.2.2.1, hAux.2.2.2.1]
        simpa only [hOldCoin] using hS0.rFailedAnyWitness hC hF
      corruptRecvDeltaOpened := fun hC hP => by
        rw [hTrSelf, hTrKeep.2.1] at hP; rw [hTrSelf, hAux.2.2.2.1]
        exact hCorDelta hC (by simpa using hP)
      pivotValid := fun hC j hj k hk => by
        rw [hTrSelf, hTrKeep.2.2.2.2.2.2.2.2] at hk
        obtain ⟨hkLt, hpLt, hSafe⟩ := hS0.pivotValid hC j hj k hk
        rw [hTrSelf, hTrKeep.1]
        refine ⟨hkLt, by omega, ?_⟩
        simpa only [trSurv, hTrKeep.2.2.1, hTrKeep.2.2.2.1, recvSideSafe, hAux.2.2.2.1,
          hAux.2.2.2.2.2] using hSafe
      corruptRecvCoinOpenTrack := fun hC p hp => by
        rw [hTrSelf, hTrKeep.1] at hp
        dsimp only
        rw [hTrSelf, hTrKeep.2.2.1, hTrKeep.2.2.2.1, hTrKeep.2.2.2.2.2.2.1,
          hTrKeep.2.2.2.2.2.2.2.1, hAux.2.2.1, hAux.2.2.2.1]
        exact hS0.corruptRecvCoinOpenTrack hC p (by omega)
      corruptRecvAudPassed := fun hC p hp hSt => by
        rw [hPh'] at hSt; rw [hTrSelf, hAux.2.2.1, hAux.2.2.2.1]
        exact hAud hC p hp (by cases next <;> exact hSt)
      corruptRecvNoFailAfterAudit := fun hC hSt _ => by
        rw [hPh'] at hSt; rw [hTrSelf]; exact hNoFail hC hSt
      corruptRecvVerZ := fun hC d1 hd1 j hj => by
        rw [hPh', hNextData, Option.some.injEq] at hd1; subst hd1; rw [hPh'] at hj
        rw [hAux.2.2.2.1]; exact hVerZ hC j hj
      corruptRecvAlignMatch := fun hC d1 hd1 j hj1 hj2 => by
        rw [hPh', hNextData, Option.some.injEq] at hd1; subst hd1; rw [hTrSelf] at hj2
        rw [hAux.2.2.2.1]; exact hCorAlign hC j hj1 hj2
      corruptRecvVerCirc := fun hC d1 hd1 g hg hgl => by
        rw [hPh', hNextData, Option.some.injEq] at hd1; subst hd1; rw [hPh'] at hgl
        dsimp only
        rw [hAux.2.2.2.1, hAux.2.2.2.2.1]; exact hVerCirc hC g hg hgl
      corruptRecvNoEarlySub := fun hC _ =>
        hS0.corruptRecvNoEarlySub hC (by omega)
      honestAudOpened := fun hNC p hp => by
        rw [hTrSelf, hTrKeep.1] at hp
        dsimp only
        rw [hTrSelf, hTrKeep.2.2.1, hTrKeep.2.2.2.1, hAux.2.2.1]
        obtain ⟨h1, ⟨a0, h2a, h2b⟩, ⟨a1, h3a, h3b⟩⟩ := hS0.honestAudOpened hNC p (by omega)
        exact ⟨by rw [hSBOpen1 _ rfl]; exact h1, ⟨a0, h2a, by rw [hSBOpen1 _ rfl]; exact h2b⟩,
          ⟨a1, h3a, by rw [hSBOpen1 _ rfl]; exact h3b⟩⟩
      honestCSOpenDom := fun p hp v hv => by
        rw [hSBOpen1 _ rfl] at hv; rw [hTrSelf, hTrKeep.1, hTrKeep.2.2.1]
        simpa only [hOldCoin] using hS0.honestCSOpenDom p hp v hv
      honestCRSync := fun hNC p hp _ => by
        rw [hAux.2.1, hTrSelf, hTrKeep.2.2.2.1]
        exact hS0.honestCRSync hNC p hp (by cases h0 : sim.simSender sender otId <;>
          simp only [h0, SimSenderPhase.stage] at hOldStage ⊢ <;> omega)
      noEarlyEOpen := fun surv0 delta0 br sl hsl _ => by
        rw [hSBOpenE surv0 delta0 br sl hsl]
        exact hS0.noEarlyEOpen surv0 delta0 br sl hsl (by omega)
      honestEOpened := fun d1 sc e0 e1 h => by
        rw [hPh'] at h; exact absurd h (hNextNe.2.2.2 d1 sc e0 e1)
      honestAlignOpenDom := fun hNC surv delta br j hj1 hj2 v hv => by
        rw [hTrSelf]; exact hHonAlign hNC surv delta br j hj1 hj2 v hv
      honestEOpenDom := fun hNC surv0 delta0 br sl hsl v hv => by
        rw [hSBOpenE surv0 delta0 br sl hsl] at hv
        obtain ⟨h1, _⟩ := hS0.honestEOpenDom hNC surv0 delta0 br sl hsl v hv; simp [hOldE] at h1 }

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
      some ((rBank.bits (ySlot (cap κ) κ otId j k aud)).getD false) := by
    intro hC p hp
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
        cases bVal with
        | false => exact hTrack.1
        | true => exact hTrack.2.1
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hSome
      simp only [hbv, hyv, Option.getD_some, hw] at hMatch ⊢; exact congrArg some hMatch.symm
    · exact hS0.corruptRecvAudPassed hC p (by omega) (by simp [hph]; omega)
  rw [← MidTrack.set_self_eq track sender otId]
  refine goodInv_sender_purePhase hInv hs hot next (track sender otId) (by simp [hph])
    (by dsimp only [next]; split_ifs <;> simp)
    (by rw [hph]; dsimp only [next]; split_ifs <;> rfl)
    (by rw [hph]; dsimp only [next]; split_ifs <;> rfl) rfl (fun _ _ => ⟨rfl, rfl⟩) ?_
    (fun hr => (hInv.recvSlot sender hr otId hot).of_sender_latePhase hs
      ⟨by simp [hph, SimSenderPhase.stage], by simp [hph, SimSenderPhase.data?]⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact hS0.of_mid_step (d := d) (d' := d) (next := next) (tr' := track sender otId)
    (by simp [hph, SimSenderPhase.data?]) (by simp [hph, SimSenderPhase.stage])
    (by simp [ComOTSimState.setSender]) (by dsimp only [next]; split_ifs <;> rfl)
    (by dsimp only [next]; split_ifs <;> simp [SimSenderPhase.stage])
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, hT0.2.2.2.1,
      hT0.2.2.2.2.1⟩
    ⟨hCoin, hE0, rfl, rfl, hS0.sAlignZero.1, hS0.sAlignZero.2, rfl, rfl, rfl⟩
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (by dsimp only [next]; split_ifs with hlt
        · exact hlt
        · exact numPairs_pos κ)
    (by dsimp only [next]; split_ifs <;> exact hAl1)
    (fun _ h => by dsimp only [next] at h; split_ifs at h <;>
      simp [senderDeltaCond, SimSenderPhase.stage] at h)
    (fun _ _ h => by omega) (fun _ h => by omega)
    (fun hC p hp h => by
      dsimp only [next] at h; split_ifs at h with hlt
      · exact hAudEq hC p h
      · exact hAudEq hC p (by omega))
    (fun hC hSt => by
      have hEnd : ¬(idx + 1 < numPairs κ) := by
        dsimp only [next] at hSt; split_ifs at hSt with hlt <;> simp [SimSenderPhase.stage] at hSt
        exact hlt
      by_contra hF
      have hF' : (track sender otId).rFailedAny = true := Bool.eq_true_of_not_eq_false hF
      obtain ⟨p, hp, hNe⟩ := hS0.rFailedAnyWitness hC hF'
      exact hNe (hAudEq hC p (by omega)))
    (fun _ _ h => by dsimp only [next] at h; split_ifs at h <;> simp [senderVerZLim] at h)
    (fun _ _ _ h => by omega)
    (fun _ _ _ h => by dsimp only [next] at h; split_ifs at h <;> simp [senderVerCircLim] at h)
    hS0.honestAlignOpenDom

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
        uSlot (cap κ) κ otId] = some (tr'.sDelta p) := by
    intro p hp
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
      exact hT0.2.2.1 p (by simp [hph]; omega)
  refine goodInv_sender_purePhase hInv hs hot next tr' (by simp [hph])
    (by dsimp only [next]; split_ifs <;> simp)
    (by rw [hph]; dsimp only [next]; split_ifs <;> rfl)
    (by rw [hph]; dsimp only [next]; split_ifs <;> rfl) rfl (fun _ _ => ⟨rfl, rfl⟩) ?_
    (fun hr => (hInv.recvSlot sender hr otId hot).of_sender_latePhase hs
      ⟨by simp [hph, SimSenderPhase.stage], by simp [hph, SimSenderPhase.data?]⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact hS0.of_mid_step (d := d) (d' := d') (next := next) (tr' := tr')
    (by simp [hph, SimSenderPhase.data?]) (by simp [hph, SimSenderPhase.stage])
    (by simp [ComOTSimState.setSender]) (by dsimp only [next]; split_ifs <;> rfl)
    (by dsimp only [next]; split_ifs <;> simp [SimSenderPhase.stage])
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, hT0.2.2.2.1,
      hT0.2.2.2.2.1⟩
    ⟨hCoin, hE0, rfl, rfl, hS0.sAlignZero.1, hS0.sAlignZero.2, rfl, rfl, rfl⟩
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (by dsimp only [next]; split_ifs with h1 h2
        · exact h1
        · exact ⟨le_rfl, h2⟩
        · dsimp only [senderIdxOk]; unfold majWidth; omega)
    (by dsimp only [next]; split_ifs with h1 h2
        · exact hAl1
        · exact hAl1
        · dsimp only [senderAlEq, tr']; unfold majWidth at h2 ⊢; omega)
    (fun p h => by
      dsimp only [next] at h; split_ifs at h with h1 h2
      · exact hDeltaEq p h
      · exact hDeltaEq p (by dsimp only [senderDeltaCond] at h; omega)
      · exact hDeltaEq p (by dsimp only [senderDeltaCond] at h; omega))
    (fun _ _ h => by dsimp only [tr'] at h; omega)
    (fun _ h => by dsimp only [tr'] at h; omega)
    (fun hC p hp _ => hS0.corruptRecvAudPassed hC p hp (by simp [hph, SimSenderPhase.stage]))
    (fun hC _ => hS0.corruptRecvNoFailAfterAudit hC (by simp [hph,
      SimSenderPhase.stage]) (by simp [hph]))
    (fun _ _ h => by dsimp only [next] at h; split_ifs at h <;> simp [senderVerZLim] at h)
    (fun _ _ _ h => by dsimp only [tr'] at h; omega)
    (fun _ _ _ h => by dsimp only [next] at h; split_ifs at h <;> simp [senderVerCircLim] at h)
    (fun hNC surv delta br j hj1 hj2 v hv => by
      obtain ⟨h1, _⟩ := hS0.honestAlignOpenDom hNC surv delta br j hj1 hj2 v hv; omega)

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
  have hl01 : l1 ≠ l0 := fun h => by
    have hM := (alignList_inj hjLt hjLt h).2.2 0 (privRep_pos κ)
    cases delta 0 0 <;> simp at hM
  let op' := Function.update (Function.update (sim.simHCom.hcom.bank sender).opened l0 (some d0))
    l1 (some d1)
  have hBankSelf : sim'.simHCom.hcom.bank sender =
      { sim.simHCom.hcom.bank sender with opened := op' } := by
    simp [sim', s1, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank, op', l0,
      l1]
  have hBankOther : ∀ q ≠ sender,
      sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q := fun q hq => by
    simp [sim', s1, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_of_ne hq]
  have hRng : ∀ br, ∀ x ∈ alignList (cap κ) κ otId surv delta br j,
      x < cap κ ∨ (otBase (cap κ) κ otId ≤ x ∧ x < otBase (cap κ) κ otId + 5 * numPairs κ) := by
    intro br x hx
    simp only [alignList, List.mem_append, blockASlots, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have hr : rotIdx κ j k (surv j k) < 2 * numPairs κ := by
        simpa [numRots] using rotIdx_lt hjLt hk (surv j k)
      exact Or.inr ⟨by unfold aSlot a0Slot a1Slot; split_ifs <;> omega,
        by unfold aSlot a0Slot a1Slot; split_ifs <;> omega⟩
    · have hr : rotIdx κ 0 k (surv 0 k) < 2 * numPairs κ := by
        simpa [numRots] using rotIdx_lt (by unfold majWidth; omega) hk (surv 0 k)
      exact Or.inr ⟨by unfold aSlot a0Slot a1Slot; split_ifs <;> omega,
        by unfold aSlot a0Slot a1Slot; split_ifs <;> omega⟩
  have hSurvEq : ∀ j' < majWidth κ, ∀ k < privRep κ,
      surv j' k = trSurv κ tr' j' k := fun j' hj' k hk => by
    have hp := pairIdx_lt hj' hk
    dsimp only [surv, survSide, trSurv, tr']
    rw [hT0.1 _ (by rw [hCoin]; exact hp), hT0.2.1 _ (by simp [hph, SimSenderPhase.stage, hp])]
  have hDeltaEq : ∀ j' < majWidth κ, ∀ k < privRep κ,
      delta j' k = tr'.sDelta (pairIdx κ j' k) := fun j' hj' k hk =>
    (hT0.2.2.1 _ (by simp [hph, SimSenderPhase.stage, pairIdx_lt hj' hk])).1
  refine goodInv_sender_openStep hInv hs hot (next := next) (tr' := tr') (op' := op')
    (by simp [hph]) (by dsimp only [next]; split_ifs <;> simp)
    (by simp [ComOTSimState.setSender])
    (fun s' ot' hne => setSender_ne s1 sender s' otId ot' next hne)
    (by rw [hph]; dsimp only [next]; split_ifs <;> rfl)
    (by rw [hph]; dsimp only [next]; split_ifs <;> rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hBankSelf hBankOther
    (fun l hl => by
      have hne : ∀ br, l ≠ alignList (cap κ) κ otId surv delta br j := fun br hEq => by
        subst hEq; simp only [List.all_eq_true, decide_eq_true_eq] at hl
        have hmem : aSlot (cap κ) κ otId j 0 (surv j 0) (delta j 0 ^^ br) ∈
            alignList (cap κ) κ otId surv delta br j := by
          simp only [alignList, List.mem_append, blockASlots, List.mem_map, List.mem_range]
          exact Or.inl ⟨0, privRep_pos κ, rfl⟩
        have hlt := hl _ hmem; unfold aSlot a0Slot a1Slot otBase at hlt; split_ifs at hlt <;> omega
      simp only [op', l0, l1, Function.update_of_ne (hne true), Function.update_of_ne (hne false)])
    (fun l hl => by
      dsimp only [op']
      by_cases h1 : l = l1
      · simp [h1]
      · rw [Function.update_of_ne h1]
        by_cases h0 : l = l0
        · simp [h0]
        · rw [Function.update_of_ne h0]; exact hl)
    (fun ot' hne l hSnd => by
      simp only [op', l0, l1,
        Function.update_of_ne (isSenderList_ne_of_range (hRng true) hSnd hne.symm),
        Function.update_of_ne (isSenderList_ne_of_range (hRng false) hSnd hne.symm)])
    (fun ot' l hRec => by
      simp only [op', l0, l1,
        Function.update_of_ne (isRecvList_ne_of_senderRange (hRng true) hRec),
        Function.update_of_ne (isRecvList_ne_of_senderRange (hRng false) hRec)])
    (fun _ _ _ => rfl) ⟨rfl, rfl, fun _ _ _ => rfl, fun _ => rfl⟩ ?fot ?slot ?rtrack
  case fot =>
    refine { hInv.fotRel with
      honestSenderInRange := fun d1 hd1 sid h1 h2 h3 hab => by
        by_cases hEq : d1 = sender ∧ sid.otId = otId
        · rcases hEq with ⟨rfl, h2'⟩
          have hRot : senderRotLim κ next = numRots κ := by dsimp only [next]; split_ifs <;> rfl
          simp only [ComOTSimState.setSender, h2', Function.update_self, hRot]
          have hOld := hInv.fotRel.honestSenderInRange d1 hd1 sid h1 h2 h3 (by simp [h2', hph])
          rw [h2', hph] at hOld; dsimp only [senderRotLim] at hOld; exact hOld
        · rw [setSender_ne s1 sender d1 otId sid.otId next (not_and_or.mp hEq)] at hab ⊢
          exact hInv.fotRel.honestSenderInRange d1 hd1 sid h1 h2 h3 hab
      simABitsKnown := fun d1 hd1 ot1 hot1 j1 hj1 k1 hk1 s1' β hSome => by
        rcases hInv.fotRel.simABitsKnown d1 hd1 ot1 hot1 j1 hj1 k1 hk1 s1' β hSome with
          h1 | ⟨h2, h3⟩
        · exact Or.inl h1
        · refine Or.inr ⟨?_, ?_⟩
          · by_cases hEq : d1 = sender ∧ ot1 = otId
            · rcases hEq with ⟨rfl, rfl⟩; simp [MidTrack.set, tr', h2]
            · rw [MidTrack.set_ne track sender d1 otId ot1 tr' (not_and_or.mp hEq)]; exact h2
          · have hTrEq : (track.set sender otId tr' d1 ot1).sCS = (track d1 ot1).sCS ∧
                (track.set sender otId tr' d1 ot1).sCR = (track d1 ot1).sCR := by
              by_cases hEq : d1 = sender ∧ ot1 = otId
              · rcases hEq with ⟨rfl, rfl⟩; simp [MidTrack.set, tr']
              · rw [MidTrack.set_ne track sender d1 otId ot1 tr' (not_and_or.mp hEq)]
                exact ⟨rfl, rfl⟩
            rw [hTrEq.1, hTrEq.2]
            exact h3.imp id fun ⟨hC', hSide, hβ⟩ =>
              ⟨hC', hSide, by rw [hBankOther (1 - d1) (fun h => hs (h ▸ hC'))]; exact hβ⟩ }
  case slot =>
    have hpr : 4 ≤ privRep κ := by unfold privRep; omega
    exact hS0.of_mid_step (d := d) (d' := d') (next := next) (tr' := tr')
      (by simp [hph, SimSenderPhase.data?]) (by simp [hph, SimSenderPhase.stage])
      (by simp [ComOTSimState.setSender]) (by dsimp only [next]; split_ifs <;> rfl)
      (by dsimp only [next]; split_ifs <;> simp [SimSenderPhase.stage])
      ⟨rfl, rfl, rfl, hBankOther (1 - sender) (show 1 - sender ≠ sender by omega),
        rfl, fun _ _ _ => rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl,
        by dsimp only [d']; update_simp using hT0.2.2.2.1,
        by dsimp only [d']; update_simp using hT0.2.2.2.2.1⟩
      ⟨hCoin, hE0, rfl, rfl,
        by dsimp only [tr']; update_simp using hS0.sAlignZero.1,
        by dsimp only [tr']; update_simp using hS0.sAlignZero.2, rfl, rfl, rfl⟩
      (fun l hl => by
        rw [hBankSelf]; dsimp only [op']
        rw [Function.update_of_ne (fun h =>
          by have := congrArg List.length h; rw [alignList_length] at this; omega),
          Function.update_of_ne (fun h =>
            by have := congrArg List.length h; rw [alignList_length] at this; omega)])
      (fun surv0 delta0 br sl _ => by
        rw [hBankSelf]; dsimp only [op']
        rw [Function.update_of_ne (fun h => by
            have := congrArg List.length h; rw [eOpenList_length, alignList_length] at this; omega),
          Function.update_of_ne (fun h => by
            have := congrArg List.length h; rw [eOpenList_length,
                alignList_length] at this; omega)])
      (by dsimp only [next]; split_ifs with hlt
          · exact ⟨by omega, hlt⟩
          · dsimp only [senderIdxOk]; unfold majWidth; omega)
      (by dsimp only [next]; split_ifs with hlt
          · rfl
          · dsimp only [senderAlEq, tr']; omega)
      (fun p hp => by
        have hlt : p < numPairs κ := by
          dsimp only [next] at hp; split_ifs at hp <;> exact hp.2
        exact hT0.2.2.1 p (by simp [hph, SimSenderPhase.stage, hlt]))
      (fun j' hj1' hj2' => by
        dsimp only [tr'] at hj2'
        by_cases hje : j' = j
        · subst hje; simp [d', tr']
        · simp only [d', tr', Function.update_of_ne hje]
          exact hT0.2.2.2.2.2.2.2 j' hj1' (by omega))
      (fun _ _ p hp => (hT0.2.2.1 p (by simp [hph, SimSenderPhase.stage, hp])).2)
      (fun hC p hp _ => hS0.corruptRecvAudPassed hC p hp (by simp [hph, SimSenderPhase.stage]))
      (fun hC _ => hS0.corruptRecvNoFailAfterAudit hC (by simp [hph,
        SimSenderPhase.stage]) (by simp [hph]))
      (fun _ _ h => by dsimp only [next] at h; split_ifs at h <;> simp [senderVerZLim] at h)
      (fun hC j' hj1' hj2' => by
        dsimp only [tr'] at hj2'
        have hBA : ∀ j0, simBlockABranch (cap κ) κ sender otId j0 d' sim' =
            simBlockABranch (cap κ) κ sender otId j0 d sim := fun j0 => by
          simp only [simBlockABranch, d',
            hBankOther (1 - sender) (show 1 - sender ≠ sender by omega)]; rfl
        rw [hBA j', hBA 0]
        by_cases hje : j' = j
        · subst hje; simp only [d', Function.update_self]; exact hCorAlign hC
        · simp only [d', Function.update_of_ne hje]
          exact hS0.corruptRecvAlignMatch hC d (by simp [hph,
            SimSenderPhase.data?]) j' hj1' (by omega))
      (fun _ _ _ h => by dsimp only [next] at h; split_ifs at h <;> simp [senderVerCircLim] at h)
      (fun hNC surv' delta' br j' hj1' hj2' v hv => by
        rw [hBankSelf] at hv; dsimp only [op'] at hv
        by_cases he1 : alignList (cap κ) κ otId surv' delta' br j' = l1
        · rw [he1, Function.update_self, Option.some.injEq] at hv; subst hv
          obtain ⟨_, rfl, hM⟩ := alignList_inj hj2' hjLt he1
          refine ⟨by dsimp only [tr']; omega, true, fun k hk => ?_, by simp [tr']⟩
          have hm := hM k hk
          exact ⟨hm.1.trans (hSurvEq 0 (by unfold majWidth; omega) k hk),
            hm.2.1.trans (hSurvEq j' hjLt k hk),
            hm.2.2.1.trans (by rw [hDeltaEq 0 (by unfold majWidth; omega) k hk]),
            hm.2.2.2.trans (by rw [hDeltaEq j' hjLt k hk])⟩
        · rw [Function.update_of_ne he1] at hv
          by_cases he0 : alignList (cap κ) κ otId surv' delta' br j' = l0
          · rw [he0, Function.update_self, Option.some.injEq] at hv; subst hv
            obtain ⟨_, rfl, hM⟩ := alignList_inj hj2' hjLt he0
            refine ⟨by dsimp only [tr']; omega, false, fun k hk => ?_, by simp [tr']⟩
            have hm := hM k hk
            exact ⟨hm.1.trans (hSurvEq 0 (by unfold majWidth; omega) k hk),
              hm.2.1.trans (hSurvEq j' hjLt k hk),
              hm.2.2.1.trans (by rw [hDeltaEq 0 (by unfold majWidth; omega) k hk]),
              hm.2.2.2.trans (by rw [hDeltaEq j' hjLt k hk])⟩
          · rw [Function.update_of_ne he0] at hv
            obtain ⟨hjLtOld, br0, hM, hvEq⟩ :=
              hS0.honestAlignOpenDom hNC surv' delta' br j' hj1' hj2' v hv
            refine ⟨by dsimp only [tr']; omega, br0, hM, ?_⟩
            have hneJ : j' ≠ j := by omega
            cases br0 <;> simp [tr', Function.update_of_ne hneJ, hvEq])
  case rtrack =>
    intro hNC
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, fun _ _ => ⟨rfl, rfl⟩,
      fun _ => hE0, ⟨by simp [hph, SimSenderPhase.stage], by simp [hph, SimSenderPhase.data?]⟩,
      fun surv' delta' br j' hj1' hj2' v hv => ?_⟩
    have hjOld := (hS0.honestAlignOpenDom hNC surv' delta' br j' hj1' hj2' v hv).1
    have hne : ∀ br1, alignList (cap κ) κ otId surv' delta' br j' ≠
        alignList (cap κ) κ otId surv delta br1 j := fun br1 hEq => by
      have := (alignList_inj hj2' hjLt hEq).2.1; omega
    simpa only [op', l0, l1, Function.update_of_ne (hne true),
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
        dsimp only [next] at hj'; split_ifs at hj' <;> (simp only [senderVerZLim] at hj'; omega)
      by_cases hje : j' = j
      · subst hje; exact ⟨(hInv.bankRel (1 - sender)).comDelBits _ hZDel, hZOp⟩
      · exact hS0.corruptRecvVerZ hC d (by simp [hph, SimSenderPhase.data?]) j'
          (by simp [hph, senderVerZLim]; omega))
    (fun _ _ _ h => by dsimp only [next] at h; split_ifs at h <;> simp [senderVerCircLim] at h)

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
        dsimp only [next] at hj'; split_ifs at hj' <;> simpa [senderVerZLim] using hj'
      simp [hph, senderVerZLim, hjW]))
    (fun hC g' hg' hgl => by
      have hgLim : g' < g + 1 := by
        dsimp only [next] at hgl
        split_ifs at hgl with hlt <;> simp [senderVerCircLim] at hgl <;> omega
      by_cases hge : g' = g
      · subst hge; exact ⟨(hInv.bankRel (1 - sender)).comDelBits _ hDstDel, hGate⟩
      · exact hS0.corruptRecvVerCirc hC d (by simp [hph, SimSenderPhase.data?]) g' hg'
          (by simp [hph, senderVerCircLim]; omega))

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
        (ideal.hcomAnd.hcom.bank (1 - sender)).bits d.slotOut = some z := by
    by_cases hC : (1 - sender) ∈ C
    · obtain ⟨hrSub, hrDel, _⟩ := hCor hC
      exact ⟨hrSub, hrDel, sender_waitFinal_sound hInv hs hC hot hph hFinOp⟩
    · obtain ⟨hrSub, hFin⟩ := hHon hC
      exact ⟨hrSub, hFin hFinOp⟩
  obtain ⟨hrSub, hrDel, z, hzOut, hzBits⟩ := hReady
  have hIdComDel : (ideal.hcomAnd.hcom.bank (1 - sender)).comDelivered d.slotOut = true := by
    rw [← (hInv.bankRel (1 - sender)).comDelUser d.slotOut hOutLt]; exact hOutDel
  have hOTSelf : ideal'.otSlots sender otId =
      { ideal.otSlots sender otId with senderDelivered := true } := by
    simp [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hot, hAbF, hrDel, hSub, hrSub, hzOut,
      hzBits, hIdComDel, ComOTState.setOT]
  have hOTNe : ∀ s1 ot1, s1 ≠ sender ∨ ot1 ≠ otId → ideal'.otSlots s1 ot1 = ideal.otSlots s1 ot1 :=
    fun s1 ot1 hne => by
      simp only [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hot, hAbF, hrDel, hSub, hrSub,
        hzOut,
        hzBits, hIdComDel, Bool.not_false, Bool.and_self, decide_true, ↓reduceIte]
      exact setOT_ne ideal sender s1 otId ot1 _ hne
  have hHCom : ideal'.hcomAnd = ideal.hcomAnd := by
    simp [ideal', ComOTState.stepBackdoor, hInv.otCapEq, hot, hAbF, hrDel, hSub, hrSub, hzOut,
      hzBits, hIdComDel, ComOTState.setOT]
  have hCoin : (track sender otId).sOpenedCoin = numPairs κ := by
    simpa [hph] using hS0.sOpenedCoinEq
  have hAl : (track sender otId).sOpenedAlign = majWidth κ := by
    simpa [hph] using hS0.sOpenedAlignEq
  have hET : (track sender otId).sOpenedE = true := by simpa [hph] using hS0.sOpenedEEq
  refine
    { otCapEq := by
        simp [ComOTState.stepBackdoor, hInv.otCapEq, hot, hAbF, hrDel, hSub, hrSub, hzOut,
          hzBits, hIdComDel, ComOTState.setOT]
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
                  rw [hph]; unfold scratchOcc
                  by_cases h4 : slotOff (cap κ) κ x < 4 * numPairs κ
                  · simp only [h4, ↓reduceIte, senderRotLim]; rfl
                  · by_cases h5 : slotOff (cap κ) κ x < 5 * numPairs κ
                    · simp only [h4, h5, ↓reduceIte, senderCSLim]; rfl
                    · simp only [h4, h5, ↓reduceIte]
                simp only [ComOTSimState.setSender, Function.update_self, hOcc] at hexp
                rw [← hotEq] at hexp
                exact (hInv.bankRel q).honestScratchBits hqC x hge hlt exp hexp
              · rw [setSender_ne sim q q otId _ (.done slotC d.slotOut) (Or.inr hotEq)] at hexp
                exact (hInv.bankRel q).honestScratchBits hqC x hge hlt exp hexp }
        · exact (hInv.bankRel q).congr rfl (by rw [hHCom]) rfl (by rw [hHCom])
            (funext fun _ =>
              setSender_ne sim sender q otId _ (.done slotC d.slotOut) (Or.inl hqs)) rfl
      fotRel :=
        { hInv.fotRel with
          honestSenderInRange := fun d1 hd1 sid h1 h2 h3 hab => by
            by_cases hEq : d1 = sender ∧ sid.otId = otId
            · rcases hEq with ⟨rfl, h2'⟩
              simp only [ComOTSimState.setSender, h2', Function.update_self, senderRotLim]
              have hOld := hInv.fotRel.honestSenderInRange d1 hd1 sid h1 h2 h3 (by simp [h2', hph])
              rw [h2', hph] at hOld; dsimp only [senderRotLim] at hOld; exact hOld
            · rw [setSender_ne sim sender d1 otId sid.otId (.done slotC d.slotOut) (not_and_or.mp
                hEq)]
                at hab ⊢
              exact hInv.fotRel.honestSenderInRange d1 hd1 sid h1 h2 h3 hab }
      senderSlot := fun s1 hs1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩
          exact { hS0 with
            annMatch := fun sub h => by rw [hOTSelf, hHCom]; exact hS0.annMatch sub h
            idealSubValid := fun sub h =>
              by rw [hOTSelf] at h; rw [hHCom]; exact hS0.idealSubValid sub h
            idleIff := by simp [ComOTSimState.setSender, hS0.annSome_of_ne_idle (by simp [hph])]
            dataSub := fun _ h => by simp [ComOTSimState.setSender, SimSenderPhase.data?] at h
            doneIff := fun sc sl => by
              change (sim.setSender s1 ot1 (.done slotC d.slotOut)).simSender s1 ot1 = .done sc sl ↔
                (ideal'.otSlots s1 ot1).senderDelivered = true ∧
                  (∃ sSub, (ideal'.otSlots s1 ot1).senderSub = some sSub ∧ sSub.slotOut = sl) ∧
                  (∃ rSub, (ideal'.otSlots s1 ot1).recvSub = some rSub ∧ rSub.slotC = sc)
              simp only [ComOTSimState.setSender, Function.update_self, hOTSelf, hSub, hrSub,
                Option.some.injEq, exists_eq_left', true_and]
              exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩
            delHasSub := fun _ => by rw [hOTSelf, hSub, hrSub]; exact ⟨rfl, rfl⟩
            abortedIff := by
              change (sim.setSender s1 ot1 (.done slotC d.slotOut)).simSender s1 ot1 = .aborted ↔
                (ideal'.otSlots s1 ot1).senderAborted = true
              simp [ComOTSimState.setSender, hOTSelf, hAbF]
            notBothDoneAborted := fun _ => by rw [hOTSelf]; exact hAbF
            idxBounds := by simp [ComOTSimState.setSender]
            sOpenedCoinEq := by simp [ComOTSimState.setSender, hCoin]
            sOpenedAlignEq := by simp [ComOTSimState.setSender, hAl]
            sOpenedEEq := by simp [ComOTSimState.setSender, hET]
            trackDataMatch := fun _ h => by simp [ComOTSimState.setSender,
              SimSenderPhase.data?] at h
            waitFinalMatch := fun _ _ _ _ h => by simp [ComOTSimState.setSender] at h
            afterWaitRecvRot := fun hC j hj k hk side _ =>
              hS0.afterWaitRecvRot hC j hj k hk side (Or.inl (by simp [hph, SimSenderPhase.stage]))
            corruptRecvAudPassed := fun hC p hp _ =>
              hS0.corruptRecvAudPassed hC p hp (by simp [hph, SimSenderPhase.stage])
            corruptRecvNoFailAfterAudit := fun hC _ _ =>
              hS0.corruptRecvNoFailAfterAudit hC (by simp [hph,
                SimSenderPhase.stage]) (by simp [hph])
            corruptRecvVerZ := fun _ _ h => by simp [ComOTSimState.setSender,
              SimSenderPhase.data?] at h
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
              rw [hOTSelf]; exact hS0.honestEOpenDom hNC s0 d0 br sl hsl v hv }
        · exact (hInv.senderSlot s1 hs1 ot1 hot1).of_bank_monotone
            (setSender_ne sim sender s1 otId ot1 (.done slotC d.slotOut) (not_and_or.mp hEq))
            rfl rfl rfl (fun _ _ _ => rfl) (hOTNe _ _ (not_and_or.mp hEq)) rfl
            (fun _ _ => by rw [hHCom]) (fun _ _ => by rw [hHCom]) (fun _ _ => rfl)
            (fun _ _ _ _ ho => ho) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h)
            (fun hC hPast => corruptRecv_uSlot_isSome hInv hs1 hC hot1 hPast)
      recvSlot := fun s1 hr1 ot1 hot1 => by
        by_cases hEq : s1 = sender ∧ ot1 = otId
        · rcases hEq with ⟨rfl, rfl⟩; have hR0 := hInv.recvSlot s1 hr1 ot1 hot1
          exact { hR0 with
            annMatch := fun sub h => by rw [hOTSelf, hHCom]; exact hR0.annMatch sub h
            idealSubValid := fun sub h =>
              by rw [hOTSelf] at h; rw [hHCom]; exact hR0.idealSubValid sub h
            dataSub := fun dR h => by rw [hOTSelf]; exact hR0.dataSub dR h
            doneIff := fun a b sl => by rw [hOTSelf]; exact hR0.doneIff a b sl
            doneHasOut := fun a b sl h => by rw [hOTSelf]; exact hR0.doneHasOut a b sl h
            delHasSub := by rw [hOTSelf]; exact hR0.delHasSub
            abortedIff := by rw [hOTSelf]; exact hR0.abortedIff
            notBothDoneAborted := by rw [hOTSelf]; exact hR0.notBothDoneAborted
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
        rw [setSender_ne sim sender s1 otId ot1 (.done slotC d.slotOut)
          (Or.inl fun h => hs (h ▸ hC))]
        exact hInv.corruptSenderIdle s1 hC ot1
      corruptRecvIdle := hInv.corruptRecvIdle
      outOfRangeIdle := fun s1 ot1 hge => by
        have ho := hInv.outOfRangeIdle s1 ot1 hge
        rw [setSender_ne sim sender s1 otId ot1 (.done slotC d.slotOut) (Or.inr (by omega)),
          hOTNe s1 ot1 (Or.inr (by omega))]
        exact ho }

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
  have hl01 : l1 ≠ l0 := fun h => by
    have hM := (eOpenList_inj h).2.2 0 (privRep_pos κ)
    cases delta0 0 <;> cases dBit <;> simp at hM
  let op' := Function.update (Function.update (sim.simHCom.hcom.bank sender).opened l0 (some e0))
    l1 (some e1)
  have hBankSelf : sim'.simHCom.hcom.bank sender =
      { sim.simHCom.hcom.bank sender with opened := op' } := by
    simp [sim', s1, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank, op', l0,
      l1]
  have hBankOther : ∀ q ≠ sender,
      sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q := fun q hq => by
    simp [sim', s1, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_of_ne hq]
  have hRng : ∀ br sl, sl < cap κ → ∀ x ∈ eOpenList (cap κ) κ otId surv0 delta0 br sl,
      x < cap κ ∨ (otBase (cap κ) κ otId ≤ x ∧ x < otBase (cap κ) κ otId + 5 * numPairs κ) := by
    intro br sl hsl x hx
    simp only [eOpenList, List.mem_append, blockASlots, List.mem_map, List.mem_range,
      List.mem_singleton] at hx
    rcases hx with ⟨k, hk, rfl⟩ | rfl
    · have hr : rotIdx κ 0 k (surv0 k) < 2 * numPairs κ := by
        simpa [numRots] using rotIdx_lt (by unfold majWidth; omega) hk (surv0 k)
      exact Or.inr ⟨by unfold aSlot a0Slot a1Slot; split_ifs <;> omega,
        by unfold aSlot a0Slot a1Slot; split_ifs <;> omega⟩
    · exact Or.inl hsl
  have hpr : 4 ≤ privRep κ := by unfold privRep; omega
  have hLenNeAl : ∀ sA dA bA jA bE slE,
      alignList (cap κ) κ otId sA dA bA jA ≠ eOpenList (cap κ) κ otId surv0 delta0 bE slE := by
    intro sA dA bA jA bE slE hEq
    have := congrArg List.length hEq; rw [alignList_length, eOpenList_length] at this; omega
  have hLenNe1 : ∀ (l : List ℕ) bE slE, l.length = 1 →
      l ≠ eOpenList (cap κ) κ otId surv0 delta0 bE slE := by
    intro l bE slE hl hEq; have := congrArg List.length hEq; rw [eOpenList_length] at this; omega
  refine goodInv_sender_openStep hInv hs hot (next := .waitFinal d slotC e0 e1) (tr' := tr')
    (op' := op') (by simp [hph]) (by simp) (by simp [ComOTSimState.setSender])
    (fun s' ot' hne => setSender_ne s1 sender s' otId ot' _ hne)
    (by rw [hph]; rfl) (by rw [hph]; rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hBankSelf hBankOther
    (fun l hl => by
      have hne : ∀ br sl, l ≠ eOpenList (cap κ) κ otId surv0 delta0 br sl := fun br sl hEq => by
        subst hEq; simp only [List.all_eq_true, decide_eq_true_eq] at hl
        have hmem : aSlot (cap κ) κ otId 0 0 (surv0 0) (delta0 0 ^^ br) ∈
            eOpenList (cap κ) κ otId surv0 delta0 br sl := by
          simp only [eOpenList, List.mem_append, blockASlots, List.mem_map, List.mem_range]
          exact Or.inl ⟨0, privRep_pos κ, rfl⟩
        have hlt := hl _ hmem; unfold aSlot a0Slot a1Slot otBase at hlt; split_ifs at hlt <;> omega
      simp only [op', l0, l1, Function.update_of_ne (hne (!dBit) d.slot1),
        Function.update_of_ne (hne dBit d.slot0)])
    (fun l hl => by
      dsimp only [op']
      by_cases h1 : l = l1
      · simp [h1]
      · rw [Function.update_of_ne h1]
        by_cases h0 : l = l0
        · simp [h0]
        · rw [Function.update_of_ne h0]; exact hl)
    (fun ot' hne l hSnd => by
      simp only [op', l0, l1,
        Function.update_of_ne (isSenderList_ne_of_range (hRng (!dBit) d.slot1 hSubVal.2.1) hSnd
          hne.symm),
        Function.update_of_ne (isSenderList_ne_of_range (hRng dBit d.slot0 hSubVal.1) hSnd
          hne.symm)])
    (fun ot' l hRec => by
      simp only [op', l0, l1,
        Function.update_of_ne (isRecvList_ne_of_senderRange (hRng (!dBit) d.slot1 hSubVal.2.1)
          hRec),
        Function.update_of_ne (isRecvList_ne_of_senderRange (hRng dBit d.slot0 hSubVal.1) hRec)])
    (fun _ _ _ => rfl) ⟨hId.1, hId.2.1, hId.2.2.1, hId.2.2.2.1⟩ ?fot ?slot ?rtrack
  case fot =>
    refine { hInv.fotRel with
      honestSenderInRange := fun d1 hd1 sid h1 h2 h3 hab => by
        by_cases hEq : d1 = sender ∧ sid.otId = otId
        · rcases hEq with ⟨rfl, h2'⟩
          simp only [ComOTSimState.setSender, h2', Function.update_self, senderRotLim]
          have hOld := hInv.fotRel.honestSenderInRange d1 hd1 sid h1 h2 h3 (by simp [h2', hph])
          rw [h2', hph] at hOld; dsimp only [senderRotLim] at hOld; exact hOld
        · rw [setSender_ne s1 sender d1 otId sid.otId _ (not_and_or.mp hEq)] at hab ⊢
          exact hInv.fotRel.honestSenderInRange d1 hd1 sid h1 h2 h3 hab
      simABitsKnown := fun d1 hd1 ot1 hot1 j1 hj1 k1 hk1 s1' β hSome => by
        rcases hInv.fotRel.simABitsKnown d1 hd1 ot1 hot1 j1 hj1 k1 hk1 s1' β hSome with
          h1 | ⟨h2, h3⟩
        · exact Or.inl h1
        · refine Or.inr ⟨?_, ?_⟩
          · by_cases hEq : d1 = sender ∧ ot1 = otId
            · rcases hEq with ⟨rfl, rfl⟩; simp [MidTrack.set, tr', h2]
            · rw [MidTrack.set_ne track sender d1 otId ot1 tr' (not_and_or.mp hEq)]; exact h2
          · have hTrEq : (track.set sender otId tr' d1 ot1).sCS = (track d1 ot1).sCS ∧
                (track.set sender otId tr' d1 ot1).sCR = (track d1 ot1).sCR := by
              by_cases hEq : d1 = sender ∧ ot1 = otId
              · rcases hEq with ⟨rfl, rfl⟩; simp [MidTrack.set, tr']
              · rw [MidTrack.set_ne track sender d1 otId ot1 tr' (not_and_or.mp hEq)]
                exact ⟨rfl, rfl⟩
            rw [hTrEq.1, hTrEq.2]
            exact h3.imp id fun ⟨hC', hSide, hβ⟩ =>
              ⟨hC', hSide, by rw [hBankOther (1 - d1) (fun h => hs (h ▸ hC'))]; exact hβ⟩ }
  case slot =>
    have hTrSelf : (track.set sender otId tr') sender otId = tr' := by simp [MidTrack.set]
    have hIdS : (ideal'.otSlots sender otId).senderSub = (ideal.otSlots sender otId).senderSub ∧
        (ideal'.otSlots sender otId).senderDelivered = (ideal.otSlots sender otId).senderDelivered ∧
        (ideal'.otSlots sender otId).senderAborted = (ideal.otSlots sender otId).senderAborted := by
      by_cases hC : (1 - sender) ∈ C
      · obtain ⟨a, b, c, _⟩ := hId.2.2.2.2 hC; exact ⟨a, b, c⟩
      · rw [hId.2.2.2.1 hC]; exact ⟨rfl, rfl, rfl⟩
    have hDelF := hS0.notDelivered_of_ne_done (fun _ _ => by simp [hph])
    have hAbF := hS0.notAborted_of_ne_aborted (by simp [hph])
    have hRB : (s1.setSender sender otId (.waitFinal d slotC e0 e1)).simHCom.hcom.bank (1 -
        sender) = sim.simHCom.hcom.bank (1 - sender) :=
      hBankOther (1 - sender) (show 1 - sender ≠ sender by omega)
    refine
      { annMatch := fun sub h => by rw [hIdS.1, hId.2.1]; exact hS0.annMatch sub h
        idealSubValid := fun sub h =>
          by rw [hIdS.1] at h; rw [hId.2.1]; exact hS0.idealSubValid sub h
        idleIff := by
          simp only [ComOTSimState.setSender, Function.update_self, reduceCtorEq, false_iff]
          exact hS0.annSome_of_ne_idle (by simp [hph])
        dataSub := fun d1 hd1 => by
          simp only [ComOTSimState.setSender, Function.update_self, SimSenderPhase.data?,
            Option.some.injEq] at hd1; subst hd1; rw [hIdS.1]; exact hSub
        doneIff := fun sc sl => by simp [ComOTSimState.setSender, hIdS.2.1, hDelF]
        delHasSub := fun h => by rw [hIdS.2.1, hDelF] at h; cases h
        abortedIff := by simp [ComOTSimState.setSender, hIdS.2.2, hAbF]
        notBothDoneAborted := fun h => by rw [hIdS.2.1, hDelF] at h; cases h
        idxBounds := by simp [ComOTSimState.setSender, hslotC]
        sOpenedCoinEq := by
          simp only [ComOTSimState.setSender, Function.update_self, hTrSelf]; exact hCoin
        sOpenedAlignEq := by
          simp only [ComOTSimState.setSender, Function.update_self, hTrSelf]; exact hAl
        sOpenedEEq := by
          simp only [ComOTSimState.setSender, Function.update_self, hTrSelf]; rfl
        sAlignZero := by rw [hTrSelf]; exact hS0.sAlignZero
        trackDataMatch := fun d1 hd1 => by
          simp only [ComOTSimState.setSender, Function.update_self, SimSenderPhase.data?,
            Option.some.injEq] at hd1; subst hd1; dsimp only; rw [hTrSelf, hRB]
          exact ⟨hT0.1,
            fun p hp => by
              simp only [ComOTSimState.setSender, Function.update_self] at hp
              exact hT0.2.1 p (by simp [hph, SimSenderPhase.stage, hp.2]),
            fun p hp => by
              simp only [ComOTSimState.setSender, Function.update_self] at hp
              exact hT0.2.2.1 p (by simp [hph, SimSenderPhase.stage, hp.2]),
            hT0.2.2.2.1, hT0.2.2.2.2.1, hT0.2.2.2.2.2.1, hT0.2.2.2.2.2.2.1, hT0.2.2.2.2.2.2.2⟩
        waitFinalMatch := fun d1 sc e0' e1' h => by
          simp only [ComOTSimState.setSender, Function.update_self,
            SimSenderPhase.waitFinal.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          dsimp only; rw [hTrSelf, hRB]; refine ⟨rfl, rfl, hDOp, fun hC => ?_, fun hNC => ?_⟩
          · obtain ⟨_, _, _, hrSub, hrDel, z, hzOut, hec⟩ := hId.2.2.2.2 hC
            have hBA : simBlockABranch (cap κ) κ sender otId 0 d
                (s1.setSender sender otId (.waitFinal d slotC e0 e1)) =
                simBlockABranch (cap κ) κ sender otId 0 d sim := by
              simp only [simBlockABranch, hRB]; rfl
            exact ⟨hrSub, hrDel, z, hzOut, (hInv.bankRel (1 - sender)).comDelBits _ hCDel,
              by rw [hBA]; exact hec⟩
          · have hR0 := hInv.recvSlot sender hNC otId hot
            refine ⟨by rw [hId.2.2.2.1 hNC]; exact (hR0.annMatch _ (hAuth hNC)).1, fun hFin => ?_⟩
            have hNone := hR0.noEarlyFinalOpen d.slotOut slotC e0 e1 hSubVal.2.2.1
              (Or.inr ⟨hs, hE0⟩)
            rw [hNone] at hFin; cases hFin
        noEscapeRecv := fun hC => by rw [hTrSelf]; exact hS0.noEscapeRecv hC
        afterWaitRecvRot := fun hC j hj k hk side _ => by
          rw [hRB]; exact hS0.afterWaitRecvRot hC j hj k hk side
            (Or.inl (by simp [hph, SimSenderPhase.stage]))
        rFailedAnyWitness := fun hC hF => by
          rw [hTrSelf] at hF ⊢; dsimp only; rw [hRB]; exact hS0.rFailedAnyWitness hC hF
        corruptRecvDeltaOpened := fun hC _ p hp => by
          dsimp only; rw [hTrSelf, hRB]
          exact (hT0.2.2.1 p (by simp [hph, SimSenderPhase.stage, hp])).2
        pivotValid := fun hC j hj k hk => by
          rw [hTrSelf] at hk ⊢
          obtain ⟨a, b, c⟩ := hS0.pivotValid hC j hj k hk
          exact ⟨a, b, by dsimp only [recvSideSafe, trSurv, tr'] at c ⊢; rw [hRB]; exact c⟩
        corruptRecvCoinOpenTrack := fun hC p hp => by
          rw [hTrSelf] at hp ⊢; dsimp only; rw [hRB]; exact hS0.corruptRecvCoinOpenTrack hC p hp
        corruptRecvAudPassed := fun hC p hp _ => by
          dsimp only; rw [hTrSelf, hRB]
          exact hS0.corruptRecvAudPassed hC p hp (by simp [hph, SimSenderPhase.stage])
        corruptRecvNoFailAfterAudit := fun hC _ _ => by
          rw [hTrSelf]
          exact hS0.corruptRecvNoFailAfterAudit hC (by simp [hph,
            SimSenderPhase.stage]) (by simp [hph])
        corruptRecvVerZ := fun hC d1 hd1 j hj => by
          simp only [ComOTSimState.setSender, Function.update_self, SimSenderPhase.data?,
            Option.some.injEq] at hd1; subst hd1
          simp only [ComOTSimState.setSender, Function.update_self, senderVerZLim] at hj
          dsimp only; rw [hRB]
          exact hS0.corruptRecvVerZ hC d (by simp [hph, SimSenderPhase.data?]) j
            (by simp [hph, senderVerZLim, hj])
        corruptRecvAlignMatch := fun hC d1 hd1 j hj1 hj2 => by
          simp only [ComOTSimState.setSender, Function.update_self, SimSenderPhase.data?,
            Option.some.injEq] at hd1; subst hd1; rw [hTrSelf] at hj2; dsimp only; rw [hRB]
          have hBA : ∀ j0, simBlockABranch (cap κ) κ sender otId j0 d
              (s1.setSender sender otId (.waitFinal d slotC e0 e1)) =
              simBlockABranch (cap κ) κ sender otId j0 d sim := fun j0 => by
            simp only [simBlockABranch, hRB]; rfl
          rw [hBA j, hBA 0]
          exact hS0.corruptRecvAlignMatch hC d (by simp [hph, SimSenderPhase.data?]) j hj1 hj2
        corruptRecvVerCirc := fun hC d1 hd1 g hg hgl => by
          simp only [ComOTSimState.setSender, Function.update_self, SimSenderPhase.data?,
            Option.some.injEq] at hd1; subst hd1
          simp only [ComOTSimState.setSender, Function.update_self, senderVerCircLim] at hgl
          dsimp only; rw [hRB]
          exact hS0.corruptRecvVerCirc hC d (by simp [hph, SimSenderPhase.data?]) g hg
            (by simp [hph, senderVerCircLim, hgl])
        corruptRecvNoEarlySub := fun _ h => by
          simp [ComOTSimState.setSender, SimSenderPhase.stage] at h
        honestAudOpened := fun hNC p hp => by
          rw [hTrSelf] at hp ⊢; dsimp only; rw [hBankSelf]; dsimp only [op']
          have hop1 : ∀ l : List ℕ, l.length = 1 →
              Function.update (Function.update (sim.simHCom.hcom.bank sender).opened l0 (some e0))
                l1 (some e1) l = (sim.simHCom.hcom.bank sender).opened l := fun l hl => by
            dsimp only [l0, l1]
            have := hLenNe1 l (!dBit) d.slot1 hl; have := hLenNe1 l dBit d.slot0 hl; update_simp
          obtain ⟨h1, ⟨a0, h2a, h2b⟩, ⟨a1, h3a, h3b⟩⟩ := hS0.honestAudOpened hNC p hp
          exact ⟨by rw [hop1 _ rfl]; exact h1,
            ⟨a0, h2a, by rw [hop1 _ rfl]; exact h2b⟩,
            ⟨a1, h3a, by rw [hop1 _ rfl]; exact h3b⟩⟩
        honestCSOpenDom := fun p hp v hv => by
          rw [hBankSelf] at hv; dsimp only [op'] at hv
          rw [Function.update_of_ne (hLenNe1 _ _ _ rfl),
            Function.update_of_ne (hLenNe1 _ _ _ rfl)] at hv
          rw [hTrSelf]; exact hS0.honestCSOpenDom p hp v hv
        honestCRSync := fun hNC p hp _ => by
          rw [hTrSelf]; exact hS0.honestCRSync hNC p hp (by simp [hph, SimSenderPhase.stage])
        noEarlyEOpen := fun _ _ _ _ _ h => by
          simp [ComOTSimState.setSender, SimSenderPhase.stage] at h
        honestEOpened := fun d1 sc e0' e1' h => by
          simp only [ComOTSimState.setSender, Function.update_self,
            SimSenderPhase.waitFinal.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rw [hBankSelf, hTrSelf]; dsimp only [op', tr']
          exact ⟨by rw [Function.update_of_ne hl01.symm, Function.update_self],
            by rw [Function.update_self]⟩
        honestAlignOpenDom := fun hNC sA dA br j' hj1' hj2' v hv => by
          rw [hBankSelf] at hv; dsimp only [op'] at hv
          rw [Function.update_of_ne (hLenNeAl sA dA br j' (!dBit) d.slot1),
            Function.update_of_ne (hLenNeAl sA dA br j' dBit d.slot0)] at hv
          rw [hTrSelf]; exact hS0.honestAlignOpenDom hNC sA dA br j' hj1' hj2' v hv
        honestEOpenDom := fun hNC s0' d0' br sl hsl v hv => by
          rw [hBankSelf] at hv; dsimp only [op'] at hv; rw [hTrSelf, hIdS.1]
          have hS0Eq : ∀ k < privRep κ, surv0 k = trSurv κ tr' 0 k ∧
              delta0 k = tr'.sDelta (pairIdx κ 0 k) := fun k hk => by
            have hp : pairIdx κ 0 k < numPairs κ := pairIdx_lt (by unfold majWidth; omega) hk
            exact ⟨by dsimp only [surv0, survSide, trSurv, tr']
                      rw [hT0.1 _ (by rw [hCoin]; exact hp),
                        hT0.2.1 _ (by simp [hph, SimSenderPhase.stage, hp])],
              (hT0.2.2.1 _ (by simp [hph, SimSenderPhase.stage, hp])).1⟩
          by_cases he1 : eOpenList (cap κ) κ otId s0' d0' br sl = l1
          · rw [he1, Function.update_self, Option.some.injEq] at hv; subst hv
            obtain ⟨_, rfl, hM⟩ := eOpenList_inj he1
            refine ⟨rfl, !dBit, ⟨d.slot0, d.slot1, d.slotOut⟩, hSub, fun k hk => ?_,
              Or.inr ⟨rfl, rfl, rfl⟩⟩
            have hm := hM k hk; have hs0 := hS0Eq k hk
            exact ⟨hm.1.trans hs0.1, hm.2.trans (by rw [hs0.2])⟩
          · rw [Function.update_of_ne he1] at hv
            by_cases he0 : eOpenList (cap κ) κ otId s0' d0' br sl = l0
            · rw [he0, Function.update_self, Option.some.injEq] at hv; subst hv
              obtain ⟨_, rfl, hM⟩ := eOpenList_inj he0
              refine ⟨rfl, dBit, ⟨d.slot0, d.slot1, d.slotOut⟩, hSub, fun k hk => ?_,
                Or.inl ⟨rfl, rfl, rfl⟩⟩
              have hm := hM k hk; have hs0 := hS0Eq k hk
              exact ⟨hm.1.trans hs0.1, hm.2.trans (by rw [hs0.2])⟩
            · rw [Function.update_of_ne he0] at hv
              have hNone := hS0.noEarlyEOpen s0' d0' br sl hsl (by simp [hph, SimSenderPhase.stage])
              rw [hNone] at hv; cases hv }
  case rtrack =>
    intro _; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl,
      fun _ _ => ⟨rfl, rfl⟩, fun h => by simp [tr'] at h,
      ⟨by simp [hph, SimSenderPhase.stage], by simp [hph, SimSenderPhase.data?]⟩,
      fun sA dA br j' _ _ v hv => by
        dsimp only [op', l0, l1]
        rw [Function.update_of_ne (hLenNeAl sA dA br j' (!dBit) d.slot1),
          Function.update_of_ne (hLenNeAl sA dA br j' dBit d.slot0)]; exact hv⟩

/-! ### Top-level outer-step preservation: `midInv_step_senderStep` and `midInv_step_deliverD` -/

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
      fun _ => by rw [hC_val]; rfl,
      fun sa ota ra ba hs0 => by
        have ha := hA_ext sa ota ra ba hs0
        have hb := hB_ext sa ota ra ba (by rw [ha]; exact hs0)
        exact (hC_ext sa ota ra ba (by rw [hb, ha]; exact hs0)).trans (hb.trans ha),
      fun sa ota ra ba hDiff => by
        by_cases hc : s3.simABits sa ota ra ba = sB.simABits sa ota ra ba
        · by_cases hb : sB.simABits sa ota ra ba = sA.simABits sa ota ra ba
          · by_contra hNot; apply hDiff; rw [hc, hb]; exact hA_ne sa ota ra ba (by tauto)
          · by_contra hNot; apply hb; exact hB_ne sa ota ra ba (by tauto)
        · by_contra hNot; apply hc; exact hC_ne sa ota ra ba (by tauto)⟩
  · simp only [hRC, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      PMF.pure_bind, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx3
    rcases hx3 with ⟨⟨_, hSim'⟩, hId'⟩
    exact ⟨cS, a0, a1, sB, hId', hSim',
      ⟨hB_H.trans hA_H, hB_F.trans hA_F, hB_S.trans hA_S, hB_R.trans hA_R,
        hB_SA.trans hA_SA, hB_RA.trans hA_RA, hB_CR.trans hA_CR⟩,
      hA0B, hB_val, fun h => absurd h hRC,
      fun sa ota ra ba hs0 => by
        have ha := hA_ext sa ota ra ba hs0
        exact (hB_ext sa ota ra ba (by rw [ha]; exact hs0)).trans ha,
      fun sa ota ra ba hDiff => by
        by_cases hb : sB.simABits sa ota ra ba = sA.simABits sa ota ra ba
        · by_contra hNot; apply hDiff; rw [hb]; exact hA_ne sa ota ra ba (by tauto)
        · by_contra hNot; apply hb; exact hB_ne sa ota ra ba (by tauto)⟩

/-- `midInv` is preserved under outer `senderStep` network queries. -/
theorem midInv_step_senderStep (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId : ℕ) (s : (midMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (midMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((midMachine cap otCap κ C).handle
      (.inr (.inr (.outer (.senderStep sender otId))))).run s)).support) :
    midInv cap otCap κ C y.2 := by
  refine midInv_outer_party_step (.senderStep sender otId) sender s hs y hy
    (simHandleSenderStep C (cap κ) (otCap κ) κ sender otId) (fun _ => rfl)
    (fun _ _ hC => ⟨by simp [shouldEscape, hC], by simp [updateTrack, hC]⟩)
    fun sim ideal track hs hC rOut sim' ideal' hx hEsc => ?_
  obtain ⟨s1, hs1Run, hInv1, hH1, hF1, hA1, _, hS1, _⟩ := runWith_simSyncOT_ext hs sender otId
  simp only [simHandleSenderStep, ProbOracleComp.runWith_bind, hs1Run, PMF.pure_bind] at hx
  have hNotIdleHot : s1.simSender sender otId ≠ .idle → otId < otCap κ := fun hne => by
    by_contra hge
    exact hne (hInv1.outOfRangeIdle sender otId (by omega)).1
  have hSamePh : ∀ ph, s1.simSender sender otId = ph → (∀ d, ph ≠ .rotSend d 0) →
      sim.simSender sender otId = ph := fun ph h1 hne => by
    rcases hS1 with hEq | ⟨_, d0, hRS⟩
    · rw [← hEq, h1]
    · rw [h1] at hRS; exact absurd hRS (hne d0)
  have hAbort : ∀ hne : s1.simSender sender otId ≠ .idle,
      (∀ sc sl, s1.simSender sender otId ≠ .done sc sl) →
      s1.simSender sender otId ≠ .aborted →
      ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
        (do let _ ← queryNet (.inr (.abortOT sender otId sender))
            return (ComOTNetR.ack, s1.setSender sender otId .aborted)) ideal).support →
      GoodInv C cap otCap κ sim' ideal' track := fun h1 h2 h3 hq => by
    rw [ProbOracleComp.runWith_bind] at hq; erw [ProbOracleComp.runWith_query] at hq
    simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
    rcases hq with ⟨⟨_, rfl⟩, rfl⟩
    exact goodInv_sender_abort hInv1 hC (hNotIdleHot h1) h1 h2 h3
  have hCheck2 : ∀ (p1 p2 : Bool)
      (body : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState)),
      s1.simSender sender otId ≠ .idle → (∀ sc sl, s1.simSender sender otId ≠ .done sc sl) →
      s1.simSender sender otId ≠ .aborted →
      ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C)
        (if (!p1 && (s1.simHCom.hcom.bank (1 - sender)).aborted) ||
            (!p2 && (s1.simHCom.hcom.bank (1 - sender)).aborted) then
          (do let _ ← queryNet (.inr (.abortOT sender otId sender))
              return (ComOTNetR.ack, s1.setSender sender otId .aborted))
        else if p1 && p2 then body else pure (.ack, s1)) ideal).support →
      (p1 = true → p2 = true →
        ((rOut, sim'), ideal') ∈ (ProbOracleComp.runWith (idealPureOracle C) body ideal).support →
        GoodInv C cap otCap κ sim' ideal' track) →
      GoodInv C cap otCap κ sim' ideal' track := fun p1 p2 body h1 h2 h3 hq hBody => by
    by_cases ha : ((!p1 && (s1.simHCom.hcom.bank (1 - sender)).aborted) ||
        (!p2 && (s1.simHCom.hcom.bank (1 - sender)).aborted)) = true
    · simp only [ha, ↓reduceIte] at hq; exact hAbort h1 h2 h3 hq
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hq
      by_cases hb : (p1 && p2) = true
      · simp only [hb, ↓reduceIte] at hq
        exact hBody ((Bool.and_eq_true _ _).mp hb).1 ((Bool.and_eq_true _ _).mp hb).2 hq
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
        rcases hq with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
  cases hph1 : s1.simSender sender otId with
  | rotSend d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    simp only [hph1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩
    have hTrEq : ∀ simNext, updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim simNext track = track := fun simNext =>
          by
      rcases hS1 with hEq | ⟨hId, _⟩
      · simp [updateTrack, updateTrackSenderStep, hC, hot, ← hEq, hph1, MidTrack.set_self_eq]
      · simp [updateTrack, updateTrackSenderStep, hC, hot, hId, MidTrack.set_self_eq]
    rw [hTrEq]; exact goodInv_senderStep_rotSend hInv1 hC hot hph1
  | waitRecvRot d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim sim' track = track := by
      simp [updateTrack, updateTrackSenderStep, hC, hot, hph0, MidTrack.set_self_eq]
    rw [hTrEq]; simp only [hph1] at hx
    let sb := bSlot (cap κ) κ otId (idx / 2 / privRep κ) (idx / 2 % privRep κ)
      (decide (idx % 2 = 1))
    let sy := ySlot (cap κ) κ otId (idx / 2 / privRep κ) (idx / 2 % privRep κ)
      (decide (idx % 2 = 1))
    let rBank := s1.simHCom.hcom.bank (1 - sender)
    by_cases h1 : ((!rBank.comDelivered sb && rBank.aborted) ||
        (!rBank.comDelivered sy && rBank.aborted)) = true
    · dsimp only [sb, sy, rBank] at h1; simp only [h1, ↓reduceIte] at hx
      exact hAbort (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx
    · dsimp only [sb, sy, rBank] at h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases h2 : (rBank.comDelivered sb && rBank.comDelivered sy) = true
      · dsimp only [sb, sy, rBank] at h2
        simp only [h2, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        exact goodInv_senderStep_waitRecvRot hInv1 hC hot hph1
          ((Bool.and_eq_true _ _).mp h2).1 ((Bool.and_eq_true _ _).mp h2).2
      · dsimp only [sb, sy, rBank] at h2
        simp only [h2, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
  | coinCommit d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim sim' track = track := by
      simp [updateTrack, updateTrackSenderStep, hC, hot, hph0, MidTrack.set_self_eq]
    rw [hTrEq]
    simp only [hph1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩
    exact goodInv_senderStep_coinCommit hInv1 hC hot hph1
  | coinOpen d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    obtain ⟨cS, a0, a1, s3, rfl, hSimEq, h3Aux, h3a0, h3a1, h3sv, h3ext, h3dom⟩ :=
      runWith_coinOpen_step hx
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim sim' track =
        track.set sender otId (updateTrackSenderStep C (cap κ) κ sender otId s1 sim'
          (track sender otId)) := by
      simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte,
        updateTrackSenderStep, hph0, hph1, recvSideSafe, hH1, hF1]; rfl
    rw [hTrEq]; rw [hTrEq] at hEsc; subst sim'
    refine goodInv_senderStep_coinOpen hInv1 hC hot hph1 cS a0 a1
      h3Aux h3a0 h3a1 h3sv h3ext h3dom fun hRC => ?_
    simpa [shouldEscape, hC, hRC, hot, hph0, MidTrack.set] using hEsc
  | auditVerify d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim sim' track = track := by
      simp [updateTrack, updateTrackSenderStep, hC, hot, hph0, MidTrack.set_self_eq]
    rw [hTrEq]; simp only [hph1] at hx
    let lb := [bSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2
      (d.cSBits idx ^^ d.cRBits idx)]
    let ly := [ySlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2
      (d.cSBits idx ^^ d.cRBits idx)]
    let rBank := s1.simHCom.hcom.bank (1 - sender)
    refine hCheck2 (rBank.openDelivered lb) (rBank.openDelivered ly) _
      (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx fun _ _ hx => ?_
    cases hbo : rBank.opened lb with
    | none =>
      dsimp only [lb, rBank] at hbo
      simp only [hbo, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
    | some bVal =>
      cases hyo : rBank.opened ly with
      | none =>
        dsimp only [lb, ly, rBank] at hbo hyo
        simp only [hbo, hyo, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
      | some yVal =>
        dsimp only [lb, ly, rBank] at hbo hyo; simp only [hbo, hyo] at hx
        by_cases hm : (yVal == (s1.simABits sender otId (rotIdx κ (decodePair κ idx).1
            (decodePair κ idx).2 (d.cSBits idx ^^ d.cRBits idx)) bVal).getD false) = true
        · simp only [hm, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩
          exact goodInv_senderStep_auditVerify hInv1 hC hot hph1 hbo hyo (beq_iff_eq.mp hm)
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hx
          exact hAbort (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx
  | waitDelta d idx =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    let ld := [bSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2
      (!(d.cSBits idx ^^ d.cRBits idx)), uSlot (cap κ) κ otId]
    let rBank := s1.simHCom.hcom.bank (1 - sender)
    by_cases h1 : (!rBank.openDelivered ld && rBank.aborted) = true
    · dsimp only [ld, rBank] at h1; simp only [h1, ↓reduceIte] at hx
      have hND : (s1.simHCom.hcom.bank (1 - sender)).openDelivered [bSlot (cap κ) κ otId
          (decodePair κ idx).1 (decodePair κ idx).2 (!(d.cSBits idx ^^ d.cRBits idx)),
          uSlot (cap κ) κ otId] = false := by
        simpa [Bool.and_eq_true] using ((Bool.and_eq_true _ _).mp h1).1
      have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
          sim sim' track = track := by
        simp [updateTrack, updateTrackSenderStep, hC, hot, hph0, ← hH1, hND,
          MidTrack.set_self_eq]
      rw [hTrEq]
      exact hAbort (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx
    · dsimp only [ld, rBank] at h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases h2 : rBank.openDelivered ld = true
      · dsimp only [ld, rBank] at h2; simp only [h2, ↓reduceIte] at hx
        cases hdo : rBank.opened ld with
        | none =>
          dsimp only [ld, rBank] at hdo
          simp only [hdo, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩
          have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender
              otId)))
              sim sim' track = track := by
            simp [updateTrack, updateTrackSenderStep, hC, hot, hph0, ← hH1, h2, hdo,
              MidTrack.set_self_eq]
          rw [hTrEq]; exact hInv1
        | some deltaVal =>
          dsimp only [ld, rBank] at hdo
          simp only [hdo, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩
          simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte,
            updateTrackSenderStep, hph0, ← hH1, h2, hdo]
          exact goodInv_senderStep_waitDelta hInv1 hC hot hph1 hdo
      · dsimp only [ld, rBank] at h2
        simp only [h2, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        have h2f : (sim'.simHCom.hcom.bank (1 - sender)).openDelivered [bSlot (cap κ) κ otId
            (decodePair κ idx).1 (decodePair κ idx).2 (!(d.cSBits idx ^^ d.cRBits idx)),
            uSlot (cap κ) κ otId] = false := Bool.eq_false_iff.mpr h2
        have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender
            otId)))
            sim sim' track = track := by
          simp [updateTrack, updateTrackSenderStep, hC, hot, hph0, ← hH1, h2f,
            MidTrack.set_self_eq]
        rw [hTrEq]; exact hInv1
  | openAlign d j =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    simp only [hph1] at hx
    let surv := survSide κ d.cSBits d.cRBits
    let delta := fun j' k' => d.deltaBits (pairIdx κ j' k')
    have hP : ∃ d0 d1 : Bool, ideal' = ideal ∧
        sim' = ((s1.openSlot sender (alignList (cap κ) κ otId surv delta false j) d0).openSlot
          sender (alignList (cap κ) κ otId surv delta true j) d1).setSender sender otId
          (let d' : SimSenderData :=
            { d with align0 := Function.update d.align0 j d0
                     align1 := Function.update d.align1 j d1 }
           if j + 1 < majWidth κ then .openAlign d' (j + 1) else .verifyZ d' 0) ∧
        ((1 - sender) ∈ C →
          let uCom :=
              ((s1.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD false
          (if uCom then d1 else d0) =
            (simBlockABranch (cap κ) κ sender otId j d s1 ^^
              simBlockABranch (cap κ) κ sender otId 0 d s1)) := by
      by_cases hRC : (1 - sender) ∈ C
      · simp only [hRC, ↓reduceIte] at hx
        rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hx
        obtain ⟨⟨⟨d0, d1⟩, idA⟩, hPair, hx2⟩ := hx
        simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx2
        rcases hx2 with ⟨⟨_, rfl⟩, rfl⟩
        rw [ProbOracleComp.runWith_sample_bind] at hPair
        simp only [ProbOracleComp.runWith_pure] at hPair
        supp_cases hPair with ⟨dnu, _, hEq, rfl⟩
        refine ⟨d0, d1, rfl, rfl, fun _ => ?_⟩
        cases hu : ((s1.simHCom.hcom.bank (1 - sender)).bits (uSlot (cap κ) κ otId)).getD
          false <;>
          simp only [hu, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq <;>
          rcases hEq with ⟨rfl, rfl⟩ <;> rfl
      · simp only [hRC, ↓reduceIte] at hx
        rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hx
        obtain ⟨⟨⟨d0, d1⟩, idA⟩, hPair, hx2⟩ := hx
        simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx2
        rcases hx2 with ⟨⟨_, rfl⟩, rfl⟩
        rw [ProbOracleComp.runWith_sample_bind] at hPair
        simp only [PMF.mem_support_bind_iff] at hPair
        obtain ⟨x0, _, hPair2⟩ := hPair
        rw [ProbOracleComp.runWith_sample_bind] at hPair2
        simp only [ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hPair2
        obtain ⟨x1, _, _, rfl⟩ := hPair2; exact ⟨d0, d1, rfl, rfl, fun h => absurd h hRC⟩
    obtain ⟨d0, d1, rfl, rfl, hCorAl⟩ := hP
    have hjBd : 1 ≤ j ∧ j < majWidth κ := by
      simpa [hph1] using (hInv1.senderSlot sender hC otId hot).idxBounds
    have hjLt : j < majWidth κ := hjBd.2
    have hl01 : alignList (cap κ) κ otId surv delta true j ≠
        alignList (cap κ) κ otId surv delta false j := fun h => by
      have hM := (alignList_inj hjLt hjLt h).2.2 0 (privRep_pos κ)
      cases delta 0 0 <;> simp at hM
    let d' : SimSenderData :=
      { d with align0 := Function.update d.align0 j d0,
               align1 := Function.update d.align1 j d1 }
    let simAl :=
      ((s1.openSlot sender (alignList (cap κ) κ otId surv delta false j) d0).openSlot
        sender (alignList (cap κ) κ otId surv delta true j) d1).setSender sender otId
        (if j + 1 < majWidth κ then .openAlign d' (j + 1) else .verifyZ d' 0)
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim simAl track =
        track.set sender otId { track sender otId with
          sAlign0 := Function.update (track sender otId).sAlign0 j d0
          sAlign1 := Function.update (track sender otId).sAlign1 j d1
          sOpenedAlign := j + 1 } := by
      dsimp only [surv, delta] at hl01
      simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte,
        updateTrackSenderStep, hph0, simAl, surv, delta, ComOTSimState.setSender,
        ComOTSimState.openSlot, ComOTSimState.setBank, Function.update_self,
        Function.update_of_ne hl01.symm, Option.getD_some]
    rw [hTrEq]; exact goodInv_senderStep_openAlign hInv1 hC hot d0 d1 hph1 hCorAl
  | verifyZ d j =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim sim' track = track := by
      simp [updateTrack, updateTrackSenderStep, hC, hot, hph0, MidTrack.set_self_eq]
    rw [hTrEq]; simp only [hph1] at hx
    let sz := zSlot (cap κ) κ otId j
    let lz :=
        zCheckList (cap κ) κ otId (survSide κ d.cSBits d.cRBits j) j (d.align0 j) (d.align1 j)
    let rBank := s1.simHCom.hcom.bank (1 - sender)
    refine hCheck2 (rBank.comDelivered sz) (rBank.openDelivered lz) _
      (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx fun hComDel _ hx => ?_
    cases hzo : rBank.opened lz with
    | none =>
      dsimp only [lz, rBank] at hzo
      simp only [hzo, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
    | some v =>
      dsimp only [lz, rBank] at hzo; simp only [hzo] at hx
      by_cases hm : (v == d.align0 j) = true
      · simp only [hm, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        rw [beq_iff_eq.mp hm] at hzo
        exact goodInv_senderStep_verifyZ hInv1 hC hot hph1 hComDel hzo
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hx
        exact hAbort (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx
  | verifyCirc d g =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim sim' track = track := by
      simp [updateTrack, updateTrackSenderStep, hC, hot, hph0, MidTrack.set_self_eq]
    rw [hTrEq]; simp only [hph1] at hx
    have hg : g < (majCircuit κ).gates.length := by
      simpa [hph1] using (hInv1.senderSlot sender hC otId hot).idxBounds
    have hget : (majCircuit κ).gates[g]? = some ((majCircuit κ).gates[g]'hg) :=
      List.getElem?_eq_getElem hg
    simp only [hget] at hx
    let dstSlot := majWireSlot (cap κ) κ otId ((majCircuit κ).gates[g]'hg).dst
    let rBank := s1.simHCom.hcom.bank (1 - sender)
    by_cases h1 : (!rBank.comDelivered dstSlot && rBank.aborted) = true
    · dsimp only [dstSlot, rBank] at h1; simp only [h1, ↓reduceIte] at hx
      exact hAbort (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx
    · dsimp only [dstSlot, rBank] at h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
      cases hgt : (majCircuit κ).gates[g]'hg with
      | xor dst srcs const =>
        simp only [hgt, MajGate.dst] at hx
        let lx := circXorList (cap κ) κ otId dst srcs
        by_cases h2 : (!rBank.openDelivered lx && rBank.aborted) = true
        · dsimp only [lx, rBank] at h2; simp only [h2, ↓reduceIte] at hx
          exact hAbort (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx
        · dsimp only [lx, rBank] at h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hx
          by_cases h3 : (rBank.comDelivered (majWireSlot (cap κ) κ otId dst) &&
              rBank.openDelivered lx) = true
          · dsimp only [lx, rBank] at h3; simp only [h3, ↓reduceIte] at hx
            cases hxo : rBank.opened lx with
            | none =>
              dsimp only [lx, rBank] at hxo
              simp only [hxo, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at hx
              rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
            | some v =>
              dsimp only [lx, rBank] at hxo; simp only [hxo] at hx
              by_cases hm : (v == const) = true
              · simp only [hm, ↓reduceIte, ProbOracleComp.runWith_pure,
                  PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
                rcases hx with ⟨⟨_, rfl⟩, rfl⟩
                rw [beq_iff_eq.mp hm] at hxo
                exact goodInv_senderStep_verifyCirc hInv1 hC hot hph1 hg
                  (by simpa [hgt, MajGate.dst] using ((Bool.and_eq_true _ _).mp h3).1)
                  (by simpa [hgt] using hxo)
              · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hx
                exact hAbort (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx
          · dsimp only [lx, rBank] at h3
            simp only [h3, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
            rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
      | and dst a b =>
        simp only [hgt, MajGate.dst] at hx
        cases ha : s1.simHCom.andSlots (1 - sender) (majWireSlot (cap κ) κ otId dst) with
        | verified a' b' =>
          simp only [ha] at hx
          by_cases h2 : (decide (a' = majWireSlot (cap κ) κ otId a) &&
              decide (b' = majWireSlot (cap κ) κ otId b)) = true
          · simp only [h2, ↓reduceIte] at hx
            by_cases h3 : rBank.comDelivered (majWireSlot (cap κ) κ otId dst) = true
            · dsimp only [rBank] at h3
              simp only [h3, ↓reduceIte, ProbOracleComp.runWith_pure,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
              rcases hx with ⟨⟨_, rfl⟩, rfl⟩
              obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true] using h2
              exact goodInv_senderStep_verifyCirc hInv1 hC hot hph1 hg
                (by simpa [hgt, MajGate.dst] using h3) (by simpa [hgt] using ha)
            · dsimp only [rBank] at h3
              simp only [h3, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
              rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hx
            by_cases h4 : rBank.aborted = true
            · dsimp only [rBank] at h4; simp only [h4, ↓reduceIte] at hx
              exact hAbort (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx
            · dsimp only [rBank] at h4
              simp only [h4, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
              rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
        | aborted =>
          simp only [ha] at hx
          exact hAbort (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx
        | idle | pending _ _ =>
          simp only [ha] at hx
          by_cases h2 : rBank.aborted = true
          · dsimp only [rBank] at h2; simp only [h2, ↓reduceIte] at hx
            exact hAbort (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx
          · dsimp only [rBank] at h2
            simp only [h2, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
            rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
  | waitFinal d slotC e0 e1 =>
    have hot := hNotIdleHot (by simp [hph1])
    have hph0 := hSamePh _ hph1 (fun _ => by simp)
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim sim' track = track := by
      simp [updateTrack, updateTrackSenderStep, hC, hot, hph0, MidTrack.set_self_eq]
    rw [hTrEq]; simp only [hph1] at hx
    let lf := finalCheckList (cap κ) κ otId d.slotOut slotC e0 e1
    let rBank := s1.simHCom.hcom.bank (1 - sender)
    refine hCheck2 (rBank.comDelivered d.slotOut) (rBank.openDelivered lf) _
      (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx fun hComDel _ hx => ?_
    cases hfo : rBank.opened lf with
    | none =>
      dsimp only [lf, rBank] at hfo
      simp only [hfo, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv1
    | some v =>
      dsimp only [lf, rBank] at hfo; simp only [hfo] at hx
      by_cases hm : (v == e0) = true
      · simp only [hm, ↓reduceIte] at hx
        rw [ProbOracleComp.runWith_bind] at hx; erw [ProbOracleComp.runWith_query] at hx
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inr,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        rw [beq_iff_eq.mp hm] at hfo
        exact goodInv_senderStep_waitFinal hInv1 hC hot hph1 hComDel hfo
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hx
        exact hAbort (by simp [hph1]) (fun _ _ => by simp [hph1]) (by simp [hph1]) hx
  | idle | waitCoinR _ _ | waitD _ | done _ _ | aborted =>
    simp only [hph1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.senderStep sender otId)))
        sim sim' track = track := by
      rcases hS1 with hEq | ⟨hId, _⟩
      · simp [updateTrack, updateTrackSenderStep, ← hEq, hph1, MidTrack.set_self_eq]
      · simp [updateTrack, updateTrackSenderStep, hId, MidTrack.set_self_eq]
    rw [hTrEq]; exact hInv1

/-- `midInv` is preserved under outer `deliverD` network queries. -/
theorem midInv_step_deliverD (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId slotC : ℕ) (s : (midMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s)
    (y : RoutedNetR ComOTOutput ComOTFullNetR × (midMachine cap otCap κ C).State)
    (hy : y ∈ (Machine.closeEval (((midMachine cap otCap κ C).handle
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
      · rw [← hEq, hph1]
      · rw [hph1] at hRS; cases hRS
    have hot : otId < otCap κ := by
      by_contra hge; rw [(hInv1.outOfRangeIdle sender otId (by omega)).1] at hph1; cases hph1
    simp only [hph1] at hx
    let ld := dOpenList (cap κ) κ otId slotC
    let rBank := s1.simHCom.hcom.bank (1 - sender)
    by_cases hCond : (decide (slotC < cap κ) &&
        (if (1 - sender) ∈ C then true else s1.simRecvAnn sender otId == some ⟨slotC,
          d.slotOut⟩)) = true
    · simp only [hCond, ↓reduceIte] at hx
      by_cases hAb : ((!rBank.comDelivered slotC && rBank.aborted) ||
          (!rBank.openDelivered ld && rBank.aborted)) = true
      · dsimp only [ld, rBank] at hAb; simp only [hAb, ↓reduceIte] at hx
        rw [ProbOracleComp.runWith_bind] at hx; erw [ProbOracleComp.runWith_query] at hx
        simp only [idealPureOracle, PMF.pure_bind, routedPure_inr, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl⟩, rfl⟩
        simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0,
          ComOTSimState.setSender, Function.update_self]
        exact goodInv_sender_abort hInv1 hC hot (by simp [hph1]) (fun _ _ => by simp [hph1])
          (by simp [hph1])
      · dsimp only [ld, rBank] at hAb; simp only [hAb, Bool.false_eq_true, ↓reduceIte] at hx
        by_cases hDel : (rBank.comDelivered slotC && rBank.openDelivered ld) = true
        · dsimp only [ld, rBank] at hDel; simp only [hDel, ↓reduceIte] at hx
          cases hdo : rBank.opened ld with
          | none =>
            dsimp only [ld, rBank] at hdo
            simp only [hdo, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
              Prod.mk.injEq] at hx
            rcases hx with ⟨⟨_, rfl⟩, rfl⟩
            simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0,
              hph1]
            exact hInv1
          | some dBit =>
            dsimp only [ld, rBank] at hdo; simp only [hdo] at hx
            obtain ⟨hslotC, hAuthB⟩ := by simpa [Bool.and_eq_true] using hCond
            have hCDel := ((Bool.and_eq_true _ _).mp hDel).1
            let surv0 := survSide κ d.cSBits d.cRBits 0
            let delta0 := fun k => d.deltaBits (pairIdx κ 0 k)
            have hId : ∃ e0 e1 : Bool,
                sim' = ((s1.openSlot sender (eOpenList (cap κ) κ otId surv0 delta0 dBit d.slot0)
                  e0).openSlot sender (eOpenList (cap κ) κ otId surv0 delta0 (!dBit) d.slot1)
                  e1).setSender sender otId (.waitFinal d slotC e0 e1) ∧
                ideal'.otCap = ideal.otCap ∧ ideal'.hcomAnd = ideal.hcomAnd ∧
                (∀ s2 ot2,
                  s2 ≠ sender ∨ ot2 ≠ otId → ideal'.otSlots s2 ot2 = ideal.otSlots s2 ot2) ∧
                ((1 - sender) ∉ C → ideal'.otSlots sender otId = ideal.otSlots sender otId) ∧
                ((1 - sender) ∈ C →
                  (ideal'.otSlots sender otId).senderSub =
                    (ideal.otSlots sender otId).senderSub ∧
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
              by_cases hRC : (1 - sender) ∈ C
              · simp only [hRC, ↓reduceIte] at hx
                rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hx
                obtain ⟨⟨⟨e0, e1⟩, idA⟩, hPair, hx2⟩ := hx
                simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hx2
                rcases hx2 with ⟨⟨_, rfl⟩, rfl⟩
                have hS1 := hInv1.senderSlot sender hC otId hot
                have hSub := hS1.dataSub d (by simp [hph1, SimSenderPhase.data?])
                have hSubVal := hS1.idealSubValid _ hSub
                obtain ⟨hrNone, hrDelF, hrAbF⟩ := hS1.corruptRecvNoEarlySub hRC
                  (by simp [hph1, SimSenderPhase.stage])
                have hCSome : (rBank.bits slotC).isSome = true :=
                  (hInv1.bankRel (1 - sender)).comDelBits _ hCDel
                have hIdCSome : ((ideal.hcomAnd.hcom.bank (1 - sender)).bits slotC).isSome =
                    true := by
                  rw [← (hInv1.bankRel (1 - sender)).corruptBits hRC slotC hslotC]; exact hCSome
                obtain ⟨cBit, hcBit⟩ := Option.isSome_iff_exists.mp hCSome
                obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.mp hSubVal.2.2.2.1
                obtain ⟨m1, hm1⟩ := Option.isSome_iff_exists.mp hSubVal.2.2.2.2
                have hIdC : (ideal.hcomAnd.hcom.bank (1 - sender)).bits slotC = some cBit := by
                  rw [← (hInv1.bankRel (1 - sender)).corruptBits hRC slotC hslotC]; exact hcBit
                have hCapR : (ideal.hcomAnd.hcom.bank (1 - sender)).cap = cap κ :=
                  (hInv1.bankRel (1 - sender)).idealCap
                have hSubSelf : 1 - (1 - sender) = sender := by fin_cases sender <;> decide
                let ideal1 := ideal.setOT sender otId
                  { ideal.otSlots sender otId with recvSub := some ⟨slotC, d.slotOut⟩ }
                let z0 := if cBit then m1 else m0
                let ideal2 := ideal1.setOT sender otId
                  { ideal1.otSlots sender otId with
                    recvDelivered := true, outputBit := some z0 }
                have hStep1 : routedPure C ComOTState.stepInput ComOTState.stepBackdoor
                    (.inl (1 - sender, .comOTRecv otId slotC d.slotOut)) ideal =
                    (.inl none, ideal1) := by
                  simp [routedPure, hRC, ComOTState.stepInput, hSubSelf, hInv1.otCapEq, hot,
                    hCapR,
                    hslotC, hSubVal.2.2.1, hrNone, hIdCSome, ideal1]
                have hStep2 : routedPure C ComOTState.stepInput ComOTState.stepBackdoor
                    (.inr (.deliverRecvOT sender otId)) ideal1 = (.inr .ack, ideal2) := by
                  simp [routedPure, ComOTState.stepBackdoor, ideal1, ComOTState.setOT,
                    hInv1.otCapEq,
                    hot, hrAbF, hrDelF, ComOTState.evalOT?, hSub, hm0, hm1, hIdC, ideal2, z0]
                have hStep3 : routedPure C ComOTState.stepInput ComOTState.stepBackdoor
                    (.inl (1 - sender, .queryOT sender otId)) ideal2 =
                    (.inl (some (.otRecvDone sender otId d.slot0 d.slot1 d.slotOut z0)),
                      ideal2) := by
                  simp [routedPure, hRC, ComOTState.stepInput,
                    show 1 - sender ≠ sender by omega, ideal2, ideal1, ComOTState.setOT, hSub]
                rw [ProbOracleComp.runWith_bind] at hPair
                erw [ProbOracleComp.runWith_query] at hPair
                simp only [idealPureOracle, PMF.pure_bind, hStep1] at hPair
                rw [ProbOracleComp.runWith_bind] at hPair
                erw [ProbOracleComp.runWith_query] at hPair
                simp only [idealPureOracle, PMF.pure_bind, hStep2] at hPair
                rw [ProbOracleComp.runWith_bind] at hPair
                erw [ProbOracleComp.runWith_query] at hPair
                simp only [idealPureOracle, PMF.pure_bind, hStep3] at hPair
                rw [ProbOracleComp.runWith_sample_bind] at hPair
                simp only [ProbOracleComp.runWith_pure] at hPair
                supp_cases hPair with ⟨enc, _, hEq, rfl⟩
                refine ⟨e0, e1, rfl, by simp [ideal2, ideal1, ComOTState.setOT],
                  by simp [ideal2, ideal1, ComOTState.setOT],
                  fun s2 ot2 hne => by
                    rw [setOT_ne ideal1 sender s2 otId ot2 _ hne,
                      setOT_ne ideal sender s2 otId ot2 _ hne],
                  fun h => absurd hRC h, fun _ => ?_⟩
                refine ⟨by simp [ideal2, ideal1, ComOTState.setOT],
                  by simp [ideal2, ideal1, ComOTState.setOT],
                  by simp [ideal2, ideal1, ComOTState.setOT],
                  by simp [ideal2, ideal1, ComOTState.setOT],
                  by simp [ideal2, ideal1, ComOTState.setOT], z0,
                  by simp [ideal2, ideal1, ComOTState.setOT], ?_⟩
                dsimp only [rBank] at hcBit ⊢
                simp only [hcBit, Option.getD_some] at hEq ⊢
                cases cBit <;>
                  simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq <;>
                  rcases hEq with ⟨rfl, rfl⟩ <;>
                  (cases z0 <;> cases simBlockABranch (cap κ) κ sender otId 0 d s1 <;> rfl)
              · simp only [hRC, ↓reduceIte] at hx
                rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hx
                obtain ⟨⟨⟨e0, e1⟩, idA⟩, hPair, hx2⟩ := hx
                simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hx2
                rcases hx2 with ⟨⟨_, rfl⟩, rfl⟩
                rw [ProbOracleComp.runWith_sample_bind] at hPair
                simp only [PMF.mem_support_bind_iff] at hPair
                obtain ⟨x0, _, hPair2⟩ := hPair
                rw [ProbOracleComp.runWith_sample_bind] at hPair2
                simp only [ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff, Prod.mk.injEq] at hPair2
                obtain ⟨x1, _, _, rfl⟩ := hPair2
                exact ⟨e0, e1, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ => rfl,
                  fun h => absurd h hRC⟩
            obtain ⟨e0, e1, rfl, hIdRest⟩ := hId
            simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0,
              ComOTSimState.setSender, Function.update_self, ← hH1, hdo, Option.getD_some]
            exact goodInv_deliverD_step hInv1 hC hot hslotC hph1
              (fun hNC => by simpa [hNC] using hAuthB) hCDel hdo hIdRest
        · dsimp only [ld, rBank] at hDel
          simp only [hDel, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl⟩, rfl⟩
          have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.deliverD sender otId
              slotC)))
              sim sim' track = track := by
            simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0,
              hph1]
          rw [hTrEq]; exact hInv1
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.deliverD sender otId
          slotC)))
          sim sim' track = track := by
        simp only [updateTrack, hC, not_false_eq_true, hot, and_self, ↓reduceIte, hph0, hph1]
      rw [hTrEq]; exact hInv1
  | _ =>
    have hNotWD : ∀ d, sim.simSender sender otId ≠ .waitD d := fun d h0 => by
      rcases hS1 with hEq | ⟨hId, _⟩
      · rw [hph1, h0] at hEq; cases hEq
      · rw [h0] at hId; cases hId
    simp only [hph1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, hSim⟩, hId⟩
    rw [hSim, hId]
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.deliverD sender otId slotC)))
        sim s1 track = track := by
      cases h0 : sim.simSender sender otId with
      | waitD d => exact absurd h0 (hNotWD d)
      | _ => simp [updateTrack, h0]
    rw [hTrEq]; exact hInv1

end Cslib.Crypto.Protocols.UC

