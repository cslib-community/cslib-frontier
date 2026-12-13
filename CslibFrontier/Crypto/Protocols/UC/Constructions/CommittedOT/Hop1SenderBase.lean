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
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSender
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Base
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Party
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.PMFSwap

/-!
# Hop 1 (`comOTProtocol` ↔ `midMachine`): Outer-Step Helpers and Early/Deterministic Sender Phases

This internal proof-support module provides the shared outer-step `midKernel` wrappers,
`simSyncOT`/`updateTrack` invariance, `realOf` frame lemmas for sender transitions, and exact
`midKernel` intertwining for:

* `rotSend` (eager `lensA`), `coinCommit` (eager `lensCS`), and `coinOpen` (lazy `lensCS` +
  `ensureABit` via `BoolLens.uniform_bind_of_set`).
* All deterministic `senderStep` phases (`waitRecvRot`, `auditVerify`, `waitDelta`, `verifyZ`,
  `verifyCirc`, `waitFinal`, idle/wait/terminal no-ops) and `deliverCoinR`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Shared `BoolLens`, `qOT`, `updateTrack`, and outer-step wrappers -/

/-- Pushing a uniform distribution through a `BoolLens` splits into a fresh uniform bit plus `set`.
-/
theorem BoolLens.uniform_bind_of_set {T α : Type} [Fintype T] [Nonempty T]
    (L : BoolLens T) (H : Bool → T → α) :
    (PMF.uniformOfFintype T).map (fun τ => H (L.get τ) τ) =
      unifBool.eval.bind fun v => (PMF.uniformOfFintype T).map fun τ => H v (L.set τ v) := by
  simpa only [Bool.xor_false] using L.uniform_bind_xor_set (fun _ => false) (fun _ _ => rfl) H

private theorem realSubOracle_qOT {C : Finset (Fin 2)} {sender p : Fin 2} (hp : p ∉ C)
    (sid : ComOTSid) (x : OTInput Bool) (hcom : HComAndState)
    (fot : Fin 2 → ComOTSid → Option (OTState Bool)) :
    ProbOracleComp.runWith (realSubOracle C) (qOT sender p sid x) (hcom, fot) =
      let res := dirFotStepInput sender p x ((fot sender sid).getD {})
      PMF.pure (res.1, (hcom, Function.update fot sender
        (Function.update (fot sender) sid (some res.2)))) := by
  fin_cases sender <;>
    (unfold qOT; erw [ProbOracleComp.runWith_query]; simp [realSubOracle, hp]; rfl)

private theorem midKernel_outer_strip (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : ComOTNetQ) (sim : ComOTSimState) (ideal : ComOTState) (track : MidTrack)
    (hBody :
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        (ProbOracleComp.runWith (realSubOracle C)
            (((comOTHybrid cap otCap κ C).handle (.inr nq)).run real.hyb)
            (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
          ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      (ProbOracleComp.runWith (idealPureOracle C)
          (((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run sim) ideal).bind
        fun ((r, sim'), ideal') =>
          let track' := updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim' track
          (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
            (r, packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ))) :
    (midKernel cap otCap κ C (.good sim ideal track)).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle (.inr (.inr (.outer nq)))).run s₁)) =
      (Machine.closeEval (((midMachine cap otCap κ C).handle (.inr (.inr (.outer nq)))).run
          (.good sim ideal track))).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  rw [midKernel_bind_midHandle_inr]
  dsimp only [midKernel]
  rw [PMF.bind_map]
  have h1 : ∀ τ : FullTape (otCap κ) κ,
      Machine.closeEval (((corruptRouter C (comOTProtocol cap otCap κ C)).handle
        (.inr (.inr (.outer nq)))).run
        (packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim ideal track τ))) =
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (((comOTHybrid cap otCap κ C).handle (.inr nq)).run real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩) :=
    fun τ => closeEval_real_outer cap otCap κ C nq _
  have hL : (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind
      ((fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle (.inr (.inr (.outer nq)))).run s₁)) ∘
        fun τ => packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim ideal track τ)) =
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        (ProbOracleComp.runWith (realSubOracle C)
            (((comOTHybrid cap otCap κ C).handle (.inr nq)).run real.hyb)
            (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
          ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) := by
    congr 1; funext τ; exact h1 τ
  rw [hL]; exact hBody

/-- Unified outer-step dispatcher for `midKernel` intertwining when `comOTHybrid` and `comOTSim`
guard an outer network query `nq` on `party ∈ C` and otherwise run `simSyncOT` followed by the
per-step handler. -/
private theorem midKernel_outer_party_dispatch {cap otCap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (nq : ComOTNetQ) (party sender : Fin 2) (otId : ℕ)
    (s : (midMachine cap otCap κ C).State) (hs : midInv cap otCap κ C s)
    (realBody : ComOTHybridState → ProbOracleComp ComOTPartySpec (ComOTNetR × ComOTHybridState))
    (simBody : ComOTSimState → ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState))
    (hHyb : ∀ h : ComOTHybridState, ((comOTHybrid cap otCap κ C).handle (.inr nq)).run h =
      if party ∈ C then pure (.ack, h) else realBody h)
    (hSim : ∀ st : ComOTSimState, ((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run st =
      (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
        (if party ∈ C then pure (.ack, st) else simBody st))
    (hTrCor : ∀ sim track, party ∈ C →
      updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim track = track)
    (hHon : ∀ sim ideal track, GoodInv C cap otCap κ sim ideal track → party ∉ C →
        ∀ (s1 : ComOTSimState),
        ProbOracleComp.runWith (idealPureOracle C)
          (simSyncOT C (otCap κ) sender otId sim) ideal = PMF.pure (s1, ideal) →
        GoodInv C cap otCap κ s1 ideal track →
        (∀ τ, realOf C (cap κ) (otCap κ) κ s1 ideal track τ =
          realOf C (cap κ) (otCap κ) κ sim ideal track τ) →
        (sender ∉ C → otId < otCap κ →
          s1.simSenderAnn sender otId = (ideal.otSlots sender otId).senderSub) →
        ((1 - sender) ∉ C → otId < otCap κ →
          s1.simRecvAnn sender otId = (ideal.otSlots sender otId).recvSub) →
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
          let real := realOf C (cap κ) (otCap κ) κ s1 ideal track τ
          (ProbOracleComp.runWith (realSubOracle C) (realBody real.hyb)
            (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
              ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
                packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      (ProbOracleComp.runWith (idealPureOracle C) (simBody sim) ideal).bind
        fun ((r, sim'), ideal') =>
          let track' := updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim' track
          (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
            ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ))) :
    (midKernel cap otCap κ C s).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle (.inr (.inr (.outer nq)))).run s₁)) =
      (Machine.closeEval (((midMachine cap otCap κ C).handle
          (.inr (.inr (.outer nq)))).run s)).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  rcases s with ⟨sim, ideal, track⟩ | real
  swap
  · exact midKernel_bind_midHandle_escaped cap otCap κ C _ real
  have hInv : GoodInv C cap otCap κ sim ideal track := hs
  refine midKernel_outer_strip cap otCap κ C nq sim ideal track ?_
  by_cases hp : party ∈ C
  · have hReal : ∀ τ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        (ProbOracleComp.runWith (realSubOracle C)
            (((comOTHybrid cap otCap κ C).handle (.inr nq)).run real.hyb)
            (real.hcom, real.fot)).map (fun ((r, hyb'), (hcom', fot')) =>
          ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
        PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C real) := fun τ => by
      dsimp only; rw [hHyb]; simp only [hp, ↓reduceIte]
      erw [ProbOracleComp.runWith_pure, PMF.pure_map]
    have hSimRun : ProbOracleComp.runWith (idealPureOracle C)
        (((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run sim) ideal =
        PMF.pure ((.inr (.inl .ack), sim), ideal) := by
      rw [hSim sim]; simp only [hp, ↓reduceIte, map_pure]; exact ProbOracleComp.runWith_pure _ _ _
    erw [hSimRun, PMF.pure_bind]; dsimp only; rw [← PMF.bind_pure_comp, hTrCor sim track hp]
    congr 1; funext τ; exact hReal τ
  · obtain ⟨s1, hSyncRun, hInv1, hRealSync, hAnnS, hAnnR⟩ :=
      runWith_simSyncOT_realOf hInv sender otId
    have hRhsEq : (ProbOracleComp.runWith (idealPureOracle C)
          (((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run sim) ideal).bind
        (fun ((r, sim'), ideal') =>
          let track' := updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim' track
          (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
            (r, packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ))) =
      (ProbOracleComp.runWith (idealPureOracle C) (simBody sim) ideal).bind
        (fun ((r, sim'), ideal') =>
          let track' := updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim' track
          (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
            ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ))) := by
      have hm : ((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run sim =
          (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
            simBody sim := by rw [hSim sim]; simp only [hp, ↓reduceIte]; rfl
      erw [hm, ProbOracleComp.runWith_map, PMF.bind_map]; rfl
    have hLhsEq : (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        (ProbOracleComp.runWith (realSubOracle C)
            (((comOTHybrid cap otCap κ C).handle (.inr nq)).run real.hyb)
            (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
          ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
        let real := realOf C (cap κ) (otCap κ) κ s1 ideal track τ
        (ProbOracleComp.runWith (realSubOracle C) (realBody real.hyb)
            (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
          ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) := by
      congr 1; funext τ; dsimp only; rw [← hRealSync τ]; rw [hHyb]; simp only [hp, ↓reduceIte]; rfl
    erw [hLhsEq, hRhsEq]
    exact hHon sim ideal track hInv hp s1 hSyncRun hInv1 hRealSync hAnnS hAnnR

/-- Syncing via `simSyncOT` preserves `updateTrack` on all five outer network queries. -/
private theorem updateTrack_simSyncOT_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim s1 sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} {otId : ℕ} (hInv : GoodInv C cap otCap κ sim ideal track)
    (hRun : ProbOracleComp.runWith (idealPureOracle C)
        (simSyncOT C (otCap κ) sender otId sim) ideal = PMF.pure (s1, ideal))
    (nq : ComOTNetQ)
    (hnq : nq = .senderStep sender otId ∨ (∃ b, nq = .deliverCoinR sender otId b) ∨
      (∃ sc, nq = .deliverD sender otId sc) ∨ nq = .recvStep sender otId ∨
      (∃ s0 s1', nq = .recvFinish sender otId s0 s1')) :
    updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim sim' track =
      updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) s1 sim' track := by
  obtain ⟨s1', hRun', _, hHCom, hFOT, _, hCR, hSnd, hRcv⟩ := runWith_simSyncOT_ext hInv sender otId
  rw [hRun, pmf_pure_inj, Prod.mk.injEq] at hRun'
  have hsEq : s1' = s1 := hRun'.1.symm
  subst hsEq
  rcases hnq with rfl | ⟨b, rfl⟩ | ⟨sc, rfl⟩ | rfl | ⟨s0, s1', rfl⟩
  · unfold updateTrack updateTrackSenderStep; simp only [recvSideSafe, hHCom, hFOT]
    rcases hSnd with h | ⟨h1, d, h2⟩
    · rw [h]; rfl
    · rw [h1, h2]
  · unfold updateTrack; simp only [hCR]
    rcases hSnd with h | ⟨h1, d, h2⟩
    · rw [h]
    · rw [h1, h2]
  · unfold updateTrack; simp only [hHCom]
    rcases hSnd with h | ⟨h1, d, h2⟩
    · rw [h]
    · rw [h1, h2]
  · unfold updateTrack updateTrackRecvStep; simp only [sideConsistent, sideDisagree, hHCom, hFOT]
    rcases hRcv with h | ⟨h1, d, h2⟩
    · rw [h]; rfl
    · rw [h1, h2]
  · rfl

private theorem realBank_sender_query_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} (τ : FullTape (otCap κ) κ) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let r := 1 - sender
    let rb := real.hcom.hcom.bank r
    let sb := sim.simHCom.hcom.bank r
    rb.comDelivered = sb.comDelivered ∧
    rb.openDelivered = sb.openDelivered ∧
    rb.aborted = sb.aborted ∧
    (∀ ids, ids.all (· < cap κ) = false → rb.opened ids = sb.opened ids) ∧
    (∀ idD, cap κ ≤ idD → real.hcom.andSlots r idD = sim.simHCom.andSlots r idD) := by
  intro real r rb sb
  refine ⟨?_, ?_, ?_, fun ids hnu => ?_, fun idD hge => ?_⟩
  · dsimp only [rb, real, realOf]; unfold realBank; split_ifs <;> rfl
  · dsimp only [rb, real, realOf]; unfold realBank; split_ifs <;> rfl
  · dsimp only [rb, real, realOf]; unfold realBank; split_ifs <;> rfl
  · dsimp only [rb, real, realOf]; unfold realBank; split_ifs with hrC
    · rfl
    · simp only [hnu, Bool.false_eq_true, ↓reduceIte]; rfl
  · dsimp only [real, realOf]; split_ifs with h
    · omega
    · rfl

/-- Shared `effU`/`effB`/`effY`/`effZ` and `hyb` update lemma for sender phase/opening steps. -/
private theorem realOf_sender_hyb_eff {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState} {track track' : MidTrack}
    {sender : Fin 2} {otId : ℕ}
    (hFOT : sim'.simFOT = sim.simFOT) (hCR : sim'.simSentCoinR = sim.simSentCoinR)
    (hSNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → sim'.simSender s ot = sim.simSender s ot)
    (hR : sim'.simRecv = sim.simRecv)
    (hIdHCom : ideal'.hcomAnd = ideal.hcomAnd)
    (hIdOT : ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub ∧
      (ideal'.otSlots s ot).recvSub = (ideal.otSlots s ot).recvSub ∧
      (ideal'.otSlots s ot).outputBit = (ideal.otSlots s ot).outputBit)
    (hTrNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → track' s ot = track s ot)
    (hTrRecv : (track' sender otId).rCoinSent = (track sender otId).rCoinSent ∧
      (track' sender otId).rAudited = (track sender otId).rAudited ∧
      (track' sender otId).rAudSide = (track sender otId).rAudSide ∧
      (track' sender otId).rAudB = (track sender otId).rAudB ∧
      (track' sender otId).rOpenedDelta = (track sender otId).rOpenedDelta ∧
      (track' sender otId).rDelta = (track sender otId).rDelta ∧
      (track' sender otId).rAlign0 = (track sender otId).rAlign0 ∧
      (track' sender otId).rAlign1 = (track sender otId).rAlign1 ∧
      (track' sender otId).rOpenedD = (track sender otId).rOpenedD ∧
      (track' sender otId).rDBit = (track sender otId).rDBit)
    (τ₁ τ₂ : FullTape (otCap κ) κ)
    (hEffA : ∀ s ot r b,
      effA C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) r b =
        effA C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) r b)
    (hEffCS : ∀ s ot pIdx,
      effCS κ (track' s ot) (getSlotTape τ₁ s ot) pIdx =
        effCS κ (track s ot) (getSlotTape τ₂ s ot) pIdx)
    (hOtherTape : ∀ s ot,
      (getSlotTape τ₁ s ot).b = (getSlotTape τ₂ s ot).b ∧
      (getSlotTape τ₁ s ot).u = (getSlotTape τ₂ s ot).u) :
    let real₂ := realOf C (cap κ) (otCap κ) κ sim ideal track τ₂
    let newPh := realSenderPhase C (cap κ) κ sender otId sim' ideal'
      (track' sender otId) (getSlotTape τ₁ sender otId)
    (∀ s ot, effU s ot ideal' (track' s ot) (getSlotTape τ₁ s ot) =
        effU s ot ideal (track s ot) (getSlotTape τ₂ s ot)) ∧
    (∀ s ot r, effB C κ s ot ideal' (track' s ot) (getSlotTape τ₁ s ot) r =
        effB C κ s ot ideal (track s ot) (getSlotTape τ₂ s ot) r) ∧
    (∀ s ot r, effY C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) r =
        effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) r) ∧
    (∀ s ot, effZ C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) =
        effZ C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot)) ∧
    (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ₁).hyb =
      real₂.hyb.setSender sender otId newPh ∧
    (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ₁).fot = real₂.fot := by
  intro real₂ newPh
  have hU : ∀ s ot, effU s ot ideal' (track' s ot) (getSlotTape τ₁ s ot) =
      effU s ot ideal (track s ot) (getSlotTape τ₂ s ot) := fun s ot => by
    unfold effU idealChoiceBit; rw [hIdHCom, (hIdOT s ot).2.1, (hOtherTape s ot).2]
    by_cases hEq : s = sender ∧ ot = otId
    · rcases hEq with ⟨rfl, rfl⟩; rw [hTrRecv.2.2.2.2.2.2.2.2.1, hTrRecv.2.2.2.2.2.2.2.2.2]
    · rw [hTrNe s ot (not_and_or.mp hEq)]
  have hB : ∀ s ot r, effB C κ s ot ideal' (track' s ot) (getSlotTape τ₁ s ot) r =
      effB C κ s ot ideal (track s ot) (getSlotTape τ₂ s ot) r := fun s ot r => by
    unfold effB; dsimp only; rw [hU s ot, (hOtherTape s ot).1]
    by_cases hEq : s = sender ∧ ot = otId
    · rcases hEq with ⟨rfl, rfl⟩
      rw [hTrRecv.1, hTrRecv.2.1, hTrRecv.2.2.1, hTrRecv.2.2.2.1,
        hTrRecv.2.2.2.2.1, hTrRecv.2.2.2.2.2.1]
    · rw [hTrNe s ot (not_and_or.mp hEq)]
  have hY : ∀ s ot r, effY C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) r =
      effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) r := fun s ot r => by
    unfold effY; dsimp only; rw [hB s ot r]; split_ifs
    · rw [hFOT]
    · exact hEffA s ot r _
  have hZ : ∀ s ot, effZ C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) =
      effZ C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) := fun s ot =>
    funext fun j => by
      unfold effZ effBlockY; dsimp only
      by_cases hj : j < majWidth κ
      · simp only [hj, ↓reduceIte]
        rw [xorRange_congr fun k _ => hY s ot _]
        by_cases hEq : s = sender ∧ ot = otId
        · rcases hEq with ⟨rfl, rfl⟩
          rw [hU s ot, hTrRecv.2.2.1, hTrRecv.2.2.2.2.2.2.1, hTrRecv.2.2.2.2.2.2.2.1]
        · rw [hU s ot, hTrNe s ot (not_and_or.mp hEq)]
      · simp only [hj, ↓reduceIte]
  refine ⟨hU, hB, hY, hZ, ?_, ?_⟩
  · dsimp only [real₂, realOf, ComOTHybridState.setSender]
    rw [ComOTHybridState.mk.injEq]
    refine ⟨?_, ?_, ?_, hCR, ?_, ?_⟩
    · funext p id; simp [hIdHCom]
    · funext s ot; simp [(hIdOT s ot).1]
    · funext s ot; simp [(hIdOT s ot).2.1]
    · funext s ot; by_cases hEq : s = sender ∧ ot = otId
      · rcases hEq with ⟨rfl, rfl⟩; simp [newPh]
      · have hne : s ≠ sender ∨ ot ≠ otId := not_and_or.mp hEq
        have hUpd : Function.update (fun s ot => realSenderPhase C (cap κ) κ s ot sim ideal
              (track s ot) (getSlotTape τ₂ s ot)) sender
            (Function.update (fun ot => realSenderPhase C (cap κ) κ sender ot sim ideal
              (track sender ot) (getSlotTape τ₂ sender ot)) otId newPh) s ot =
            realSenderPhase C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) := by
          exact update₂_of_ne _ sender s otId ot newPh hne
        rw [hUpd]; unfold realSenderPhase realSenderData; dsimp only
        simp only [hSNe s ot hne, hIdHCom, (hIdOT s ot).1, hEffA, hEffCS]
    · funext s ot; unfold realRecvPhase realRecvData effWire; dsimp only
      simp only [hR, hIdHCom, (hIdOT s ot).2.1, (hIdOT s ot).2.2, hB, hY, hU, hZ]
  · funext dir sid; dsimp only [real₂, realOf]; unfold realFotEntry; simp only [hFOT, hEffA, hB]

/-- Updating only `simSender sender otId`, optional `ideal` `senderAborted`/`senderDelivered`,
and `track sender otId` (preserving `effA` and `effCS`) updates ONLY `hyb.senderPhase sender otId`
in `realOf`. -/
private theorem realOf_sender_phase_only {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal ideal' : ComOTState} {track track' : MidTrack}
    {sender : Fin 2} {otId : ℕ} (nextPh : SimSenderPhase)
    (hHCom : ideal'.hcomAnd = ideal.hcomAnd)
    (hOT : ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub ∧
      (ideal'.otSlots s ot).recvSub = (ideal.otSlots s ot).recvSub ∧
      (ideal'.otSlots s ot).outputBit = (ideal.otSlots s ot).outputBit)
    (hTrNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → track' s ot = track s ot)
    (hTrRecv : (track' sender otId).rCoinSent = (track sender otId).rCoinSent ∧
      (track' sender otId).rAudited = (track sender otId).rAudited ∧
      (track' sender otId).rAudSide = (track sender otId).rAudSide ∧
      (track' sender otId).rAudB = (track sender otId).rAudB ∧
      (track' sender otId).rOpenedDelta = (track sender otId).rOpenedDelta ∧
      (track' sender otId).rDelta = (track sender otId).rDelta ∧
      (track' sender otId).rAlign0 = (track sender otId).rAlign0 ∧
      (track' sender otId).rAlign1 = (track sender otId).rAlign1 ∧
      (track' sender otId).rOpenedD = (track sender otId).rOpenedD ∧
      (track' sender otId).rDBit = (track sender otId).rDBit)
    (hEffA : ∀ (τ : FullTape (otCap κ) κ) r b,
      effA C (cap κ) κ sender otId (sim.setSender sender otId nextPh) ideal'
          (track' sender otId) (getSlotTape τ sender otId) r b =
        effA C (cap κ) κ sender otId sim ideal
          (track sender otId) (getSlotTape τ sender otId) r b)
    (hEffCS : ∀ (τ : FullTape (otCap κ) κ) pIdx,
      effCS κ (track' sender otId) (getSlotTape τ sender otId) pIdx =
        effCS κ (track sender otId) (getSlotTape τ sender otId) pIdx)
    (τ : FullTape (otCap κ) κ) :
    let sim' := sim.setSender sender otId nextPh
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let newPh := realSenderPhase C (cap κ) κ sender otId sim' ideal'
      (track' sender otId) (getSlotTape τ sender otId)
    realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ =
      { real with hyb := real.hyb.setSender sender otId newPh } := by
  intro sim' real newPh
  have hA : ∀ s ot r b,
      effA C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ s ot) r b =
        effA C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot) r b := fun s ot r b => by
    by_cases hEq : s = sender ∧ ot = otId
    · rcases hEq with ⟨rfl, rfl⟩; exact hEffA τ r b
    · rw [hTrNe s ot (not_and_or.mp hEq)]
      exact effA_congr rfl (fun _ => rfl) (fun _ br => by unfold targetE; rw [hHCom, (hOT s ot).1])
        rfl r b
  have hCS : ∀ s ot pIdx,
      effCS κ (track' s ot) (getSlotTape τ s ot) pIdx =
        effCS κ (track s ot) (getSlotTape τ s ot) pIdx := fun s ot pIdx => by
    by_cases hEq : s = sender ∧ ot = otId
    · rcases hEq with ⟨rfl, rfl⟩; exact hEffCS τ pIdx
    · rw [hTrNe s ot (not_and_or.mp hEq)]
  obtain ⟨hU, hB, hY, hZ, hHyb, hFot⟩ :=
    realOf_sender_hyb_eff (sim := sim) (sim' := sim') rfl rfl
      (fun s ot hne => setSender_ne sim sender s otId ot nextPh hne)
      rfl hHCom hOT hTrNe hTrRecv τ τ hA hCS (fun _ _ => ⟨rfl, rfl⟩)
  rw [RealFlatState.mk.injEq]
  refine ⟨hHyb, ?_, hFot⟩
  rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
  have hSH : sim'.simHCom = sim.simHCom := rfl
  refine ⟨funext fun p => ?_, by simp [real, realOf, hHCom, hSH]⟩
  dsimp only [real, realOf]; unfold realBank; by_cases hpC : p ∈ C
  · simp [hpC, hSH]
  · simp only [hpC, ↓reduceIte, hSH, hHCom, HComState.mk.injEq, true_and, and_true]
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
        · unfold effWire; rw [hZ]

/-- Updating `sim` by setting `sender`'s bank `opened` on non-user lists and `simSender sender otId`
while keeping `effA` and `effCS` unchanged updates ONLY `hyb.senderPhase sender otId` and
`hcom.hcom.bank sender.opened` in `realOf`. -/
private theorem realOf_sender_open_phase {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState} {track track' : MidTrack}
    {sender : Fin 2} (hs : sender ∉ C) {otId : ℕ}
    (hFOT : sim'.simFOT = sim.simFOT) (hCR : sim'.simSentCoinR = sim.simSentCoinR)
    (hSNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → sim'.simSender s ot = sim.simSender s ot)
    (hR : sim'.simRecv = sim.simRecv)
    (hBankNe : ∀ q ≠ sender, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q)
    (hBankSelf : sim'.simHCom.hcom.bank sender =
      { sim.simHCom.hcom.bank sender with opened := (sim'.simHCom.hcom.bank sender).opened })
    (hAnd : sim'.simHCom.andSlots = sim.simHCom.andSlots)
    (hIdHCom : ideal'.hcomAnd = ideal.hcomAnd)
    (hIdOT : ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub ∧
      (ideal'.otSlots s ot).recvSub = (ideal.otSlots s ot).recvSub ∧
      (ideal'.otSlots s ot).outputBit = (ideal.otSlots s ot).outputBit)
    (hTrNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → track' s ot = track s ot)
    (hTrRecv : (track' sender otId).rCoinSent = (track sender otId).rCoinSent ∧
      (track' sender otId).rAudited = (track sender otId).rAudited ∧
      (track' sender otId).rAudSide = (track sender otId).rAudSide ∧
      (track' sender otId).rAudB = (track sender otId).rAudB ∧
      (track' sender otId).rOpenedDelta = (track sender otId).rOpenedDelta ∧
      (track' sender otId).rDelta = (track sender otId).rDelta ∧
      (track' sender otId).rAlign0 = (track sender otId).rAlign0 ∧
      (track' sender otId).rAlign1 = (track sender otId).rAlign1 ∧
      (track' sender otId).rOpenedD = (track sender otId).rOpenedD ∧
      (track' sender otId).rDBit = (track sender otId).rDBit)
    (hOpenUser : ∀ l, l.all (· < cap κ) = true →
      (sim'.simHCom.hcom.bank sender).opened l = (sim.simHCom.hcom.bank sender).opened l)
    (τ₁ τ₂ : FullTape (otCap κ) κ)
    (hEffA : ∀ s ot r b,
      effA C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) r b =
        effA C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) r b)
    (hEffCS : ∀ s ot pIdx,
      effCS κ (track' s ot) (getSlotTape τ₁ s ot) pIdx =
        effCS κ (track s ot) (getSlotTape τ₂ s ot) pIdx)
    (hOtherTape : ∀ s ot,
      (getSlotTape τ₁ s ot).b = (getSlotTape τ₂ s ot).b ∧
      (getSlotTape τ₁ s ot).u = (getSlotTape τ₂ s ot).u) :
    let real₂ := realOf C (cap κ) (otCap κ) κ sim ideal track τ₂
    let newPh := realSenderPhase C (cap κ) κ sender otId sim' ideal'
      (track' sender otId) (getSlotTape τ₁ sender otId)
    let newBank := { real₂.hcom.hcom.bank sender with
      opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank sender).opened l
        else (sim'.simHCom.hcom.bank sender).opened l }
    realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ₁ =
      { real₂ with
        hyb := real₂.hyb.setSender sender otId newPh
        hcom := { real₂.hcom with
          hcom := { bank := Function.update real₂.hcom.hcom.bank sender newBank } } } := by
  intro real₂ newPh newBank
  obtain ⟨hU, hB, hY, hZ, hHyb, hFot⟩ :=
    realOf_sender_hyb_eff hFOT hCR hSNe hR hIdHCom hIdOT hTrNe hTrRecv τ₁ τ₂ hEffA hEffCS hOtherTape
  rw [RealFlatState.mk.injEq]
  refine ⟨hHyb, ?_, hFot⟩
  rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
  refine ⟨funext fun p => ?_, by simp [real₂, realOf, hIdHCom, hAnd]⟩
  by_cases hps : p = sender
  · subst hps; rw [Function.update_self]
    have hSCap : (sim'.simHCom.hcom.bank p).cap = (sim.simHCom.hcom.bank p).cap := by
      simpa using congrArg HComState.cap hBankSelf
    have hSBits : (sim'.simHCom.hcom.bank p).bits = (sim.simHCom.hcom.bank p).bits := by
      simpa using congrArg HComState.bits hBankSelf
    have hSCD : (sim'.simHCom.hcom.bank p).comDelivered =
        (sim.simHCom.hcom.bank p).comDelivered := by
      simpa using congrArg HComState.comDelivered hBankSelf
    have hSOD : (sim'.simHCom.hcom.bank p).openDelivered =
        (sim.simHCom.hcom.bank p).openDelivered := by
      simpa using congrArg HComState.openDelivered hBankSelf
    have hSAb : (sim'.simHCom.hcom.bank p).aborted = (sim.simHCom.hcom.bank p).aborted := by
      simpa using congrArg HComState.aborted hBankSelf
    dsimp only [newBank, real₂, realOf]; unfold realBank
    simp only [hs, ↓reduceIte, hIdHCom, hSCap, hSBits, hSCD, hSOD, hSAb, HComState.mk.injEq,
      true_and, and_true]
    funext id; by_cases hid : id < cap κ
    · simp [hid]
    · simp only [hid, ↓reduceIte]
      cases (sim.simHCom.hcom.bank p).bits id
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
        unfold effScratchBit effScratchOff; dsimp only; split_ifs
        · exact hEffA ..
        · exact hEffCS ..
        · exact hB ..
        · exact hY ..
        · exact hU ..
        · exact congrFun (hZ ..) _
        · unfold effWire; rw [hZ]
  · rw [Function.update_of_ne hps]; dsimp only [real₂, realOf]; unfold realBank
    by_cases hpC : p ∈ C
    · simp [hpC, hBankNe p hps]
    · simp only [hpC, ↓reduceIte, hBankNe p hps, hIdHCom, HComState.mk.injEq, true_and, and_true]
      funext id; by_cases hid : id < cap κ
      · simp [hid]
      · simp only [hid, ↓reduceIte]
        cases (sim.simHCom.hcom.bank p).bits id
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
          unfold effScratchBit effScratchOff; dsimp only; split_ifs
          · exact hEffA ..
          · exact hEffCS ..
          · exact hB ..
          · exact hY ..
          · exact hU ..
          · exact congrFun (hZ ..) _
          · unfold effWire; rw [hZ]

/-! ### Part 1: Eager `rotSend` and `coinCommit` -/

private theorem realOf_lensA_indep_rotSend {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .rotSend d idx) (hidx : idx < numRots κ)
    (β v : Bool) (τ : FullTape (otCap κ) κ) :
    realOf C (cap κ) (otCap κ) κ sim ideal track
        ((lensA sender ⟨otId, hot⟩ ⟨idx, hidx⟩ β).set τ v) =
      realOf C (cap κ) (otCap κ) κ sim ideal track τ := by
  let τ' := (lensA sender ⟨otId, hot⟩ ⟨idx, hidx⟩ β).set τ v
  have hS0 := hInv.senderSlot sender hs otId hot
  have hAl1 : (track sender otId).sOpenedAlign = 1 := by simpa [hph] using hS0.sOpenedAlignEq
  have hEF : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hdec := decodeRot_lt hidx
  have hRotEq : rotIdx κ (decodeRot κ idx).block (decodeRot κ idx).idx
      (decodeRot κ idx).side = idx := rotIdx_decodeRot κ idx
  have hSMNone : ((sim.simFOT sender ⟨otId, (decodeRot κ idx).block, (decodeRot κ idx).idx,
      (decodeRot κ idx).side⟩).getD {}).senderMsgs = none := by
    have h1 := hInv.fotRel.honestSenderInRange sender hs
      ⟨otId, (decodeRot κ idx).block, (decodeRot κ idx).idx, (decodeRot κ idx).side⟩
      hot hdec.1 hdec.2 (by simp [hph])
    rw [hph, hRotEq] at h1; simp only [senderRotLim, lt_self_iff_false, decide_false] at h1
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h1)
  have hSameOther : ∀ s' ot',
      (getSlotTape τ' s' ot').cS = (getSlotTape τ s' ot').cS ∧
      (getSlotTape τ' s' ot').b = (getSlotTape τ s' ot').b ∧
      (getSlotTape τ' s' ot').u = (getSlotTape τ s' ot').u := fun s' ot' => by
    dsimp only [τ', lensA]; rw [getSlotTape_update_eq]; split_ifs <;> simp
  have hAEq : ∀ s' ot' r b, ¬(s' = sender ∧ ot' = otId ∧ r = idx ∧ b = β) →
      effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r b := by
    intro s' ot' r b hne
    by_cases hso : s' = sender ∧ ot' = otId
    · obtain ⟨hsEq, hotEq⟩ := hso; subst hsEq; subst hotEq
      rw [effA_eq_rawA_of_before_align (by omega) hEF,
        effA_eq_rawA_of_before_align (by omega) hEF]
      unfold rawA; cases sim.simABits s' ot' r b with
      | some _ => rfl
      | none =>
        split_ifs with hrlt
        · simp only [τ', lensA, getSlotTape, hot, ↓reduceDIte, updateSlotTape_self]
          by_cases hri : r = idx
          · subst hri; simp [Function.update_of_ne (fun hb => hne ⟨rfl, rfl, rfl, hb⟩)]
          · have hfin : (⟨r, hrlt⟩ : Fin (numRots κ)) ≠ ⟨idx, hidx⟩ :=
              fun h => hri (congrArg Fin.val h)
            simp [Function.update_of_ne hfin]
        · rfl
    · have hl : getSlotTape τ' s' ot' = getSlotTape τ s' ot' := by
        dsimp only [τ', lensA]; exact getSlotTape_update_of_ne τ (by tauto) _
      rw [hl]
  have hU : ∀ s' ot', effU s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') =
      effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' => by
    unfold effU; rw [(hSameOther s' ot').2.2]
  have hB : ∀ s' ot' r, effB C κ s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') r =
      effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r := fun s' ot' r => by
    unfold effB; dsimp only; rw [hU, (hSameOther s' ot').2.1]
  have hYNe : ∀ s' ot' r, (s' = sender → ot' = otId → r ≠ idx) →
      effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r := by
    intro s' ot' r hne; unfold effY; dsimp only; rw [hB]; split_ifs
    · rfl
    · exact hAEq s' ot' r _ fun ⟨h1, h2, h3, _⟩ => hne h1 h2 h3
  have hNoRecvAll : (1 - sender) ∉ C →
      ¬(∀ j < majWidth κ, ∀ k < privRep κ, ∀ side,
        ((sim.simFOT sender ⟨otId, j, k, side⟩).getD {}).senderMsgs.isSome = true) :=
    fun _ hAll => by
      have h1 := hAll _ hdec.1 _ hdec.2 (decodeRot κ idx).side; rw [hSMNone] at h1; cases h1
  refine realOf_ext (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (fun s' ot' => by
      unfold realSenderPhase; by_cases hs' : s' ∈ C
      · simp [hs']
      · simp only [hs', ↓reduceIte]
        by_cases hso : s' = sender ∧ ot' = otId
        · obtain ⟨hsEq, hotEq⟩ := hso; subst hsEq; subst hotEq; simp only [hph]
          congr 1; unfold realSenderData; dsimp only; congr 1
          · funext r; split_ifs with hrlt
            · exact hAEq s' ot' r false fun ⟨_, _, h3, _⟩ => by omega
            · rfl
          · funext r; split_ifs with hrlt
            · exact hAEq s' ot' r true fun ⟨_, _, h3, _⟩ => by omega
            · rfl
        · have hl : getSlotTape τ' s' ot' = getSlotTape τ s' ot' := by
            dsimp only [τ', lensA]; exact getSlotTape_update_of_ne τ (by tauto) _
          rw [hl])
    (fun s' ot' => by
      unfold realRecvPhase; by_cases hr' : (1 - s') ∈ C
      · simp [hr']
      · simp only [hr', ↓reduceIte]
        by_cases hso : s' = sender ∧ ot' = otId
        · obtain ⟨hsEq, hotEq⟩ := hso; subst hsEq; subst hotEq
          have hR := hInv.recvSlot s' hr' ot' hot
          have hStageLt : ∀ ph, sim.simRecv s' ot' = ph →
              (ph = .idle ∨ (∃ d' i', ph = .rotChoose d' i') ∨ (∃ d' i',
                ph = .rotRecv d' i' ∧ i' ≤ idx) ∨
                ph = .aborted ∨ (∃ s0 s1 sl, ph = .done s0 s1 sl)) := by
            intro ph hEq
            cases ph with
            | idle | rotChoose _ _ | done _ _ _ | aborted => simp
            | rotRecv d' i' =>
              right; right; left; refine ⟨d', i', rfl, ?_⟩
              by_contra hgt; push Not at hgt
              have h1 := (hR.afterRotRecv _ hdec.1 _ hdec.2 (decodeRot κ idx).side
                (Or.inl (by simpa [hEq, hRotEq] using hgt))).2.2
              rw [hSMNone] at h1; cases h1
            | _ =>
              exfalso
              have h1 := (hR.afterRotRecv _ hdec.1 _ hdec.2 (decodeRot κ idx).side
                (Or.inl (by simp [hEq, SimRecvPhase.stage]))).2.2
              rw [hSMNone] at h1; cases h1
          rcases hStageLt _ rfl with hR0 | ⟨d', i', hR0⟩ | ⟨d', i', hR0, hiLe⟩ | hR0 | ⟨s0, s1, sl,
            hR0⟩
          · simp only [hR0]; cases (ideal.otSlots s' ot').recvSub <;> rfl
          · simp only [hR0]; congr 1; unfold realRecvData
            simp only [RecvOTData.mk.injEq, Nat.not_lt_zero, Bool.false_eq_true, ↓reduceIte,
              true_and, and_true]; funext r
            split_ifs <;> [exact hB ..; rfl]
          · simp only [hR0]; congr 1; unfold realRecvData
            simp only [RecvOTData.mk.injEq, Nat.not_lt_zero, Bool.false_eq_true, ↓reduceIte,
              true_and, and_true]; refine ⟨?_, ?_⟩
            · funext r; split_ifs <;> [exact hB ..; rfl]
            · funext r; split_ifs with hrlt
              · exact hYNe s' ot' r fun _ _ => by omega
              · rfl
          · simp [hR0]
          · simp [hR0]
        · have hl : getSlotTape τ' s' ot' = getSlotTape τ s' ot' := by
            dsimp only [τ', lensA]; exact getSlotTape_update_of_ne τ (by tauto) _
          rw [hl])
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
            have hot' := slotOTId_lt_of_lt (by omega) hlt
            have hpos : 0 < comOTStride κ := by unfold comOTStride; omega
            have hoff : slotOff (cap κ) κ id < comOTStride κ := Nat.mod_lt _ hpos
            have hidEq : id = otBase (cap κ) κ (slotOTId (cap κ) κ id) + slotOff (cap κ) κ id := by
              unfold otBase slotOTId slotOff
              have hdm := Nat.div_add_mod (id - cap κ) (comOTStride κ)
              rw [Nat.mul_comm] at hdm; omega
            unfold effScratchBit effScratchOff; dsimp only
            split_ifs with h1 h2 h3 h4 h5 h6
            · refine hAEq p (slotOTId (cap κ) κ id) _ _ fun ⟨hpEq, hotEq, hrEq, _⟩ => ?_
              subst hpEq
              have hOcc := (hInv.bankRel p).honestScratchBits hpC id (by omega) hlt
                (decide (slotOff (cap κ) κ id / 2 < idx)) (by
                  simp only [scratchOcc, h1, ↓reduceIte, hotEq, hph, senderRotLim])
              rw [hBit] at hOcc; simp only [Option.isSome_some, hrEq, lt_self_iff_false,
                decide_false] at hOcc; cases hOcc
            · unfold effCS; rw [(hSameOther ..).1]
            · exact hB ..
            · refine hYNe (1 - p) (slotOTId (cap κ) κ id) _ fun h1p hotEq hReq => ?_
              have hR := hInv.recvSlot sender (by rw [← h1p, fin2_sub_self]; exact hpC) otId hot
              have hyEq : ySlot (cap κ) κ otId (decodeRot κ idx).block (decodeRot κ idx).idx
                  (decodeRot κ idx).side = id := by
                unfold ySlot; rw [hRotEq, ← hotEq, ← hReq]; omega
              have h1 := hR.recvScratchHasSender.1 _ hdec.1 _ hdec.2 _ (by
                rw [← h1p, fin2_sub_self, hyEq, hBit]; rfl)
              rw [hSMNone] at h1; cases h1
            · exact hU ..
            · by_cases hso : 1 - p = sender ∧ slotOTId (cap κ) κ id = otId
              · exfalso; rcases hso with ⟨h1p, hotEq⟩
                have hR := hInv.recvSlot sender (by rw [← h1p, fin2_sub_self]; exact hpC) otId hot
                have hAll := hR.recvScratchHasSender.2 ⟨slotOff (cap κ) κ id, by omega, hoff, by
                  rw [← h1p, fin2_sub_self, ← hotEq, ← hidEq, hBit]; rfl⟩
                exact hNoRecvAll (by rw [← h1p, fin2_sub_self]; exact hpC) hAll
              · have hl : getSlotTape τ' (1 - p) (slotOTId (cap κ) κ id) =
                    getSlotTape τ (1 - p) (slotOTId (cap κ) κ id) := by
                  dsimp only [τ', lensA]; exact getSlotTape_update_of_ne τ (by tauto) _
                rw [hl]
            · by_cases hso : 1 - p = sender ∧ slotOTId (cap κ) κ id = otId
              · exfalso; rcases hso with ⟨h1p, hotEq⟩
                have hR := hInv.recvSlot sender (by rw [← h1p, fin2_sub_self]; exact hpC) otId hot
                have hAll := hR.recvScratchHasSender.2 ⟨slotOff (cap κ) κ id, by omega, hoff, by
                  rw [← h1p, fin2_sub_self, ← hotEq, ← hidEq, hBit]; rfl⟩
                exact hNoRecvAll (by rw [← h1p, fin2_sub_self]; exact hpC) hAll
              · have hl : getSlotTape τ' (1 - p) (slotOTId (cap κ) κ id) =
                    getSlotTape τ (1 - p) (slotOTId (cap κ) κ id) := by
                  dsimp only [τ', lensA]; exact getSlotTape_update_of_ne τ (by tauto) _
                rw [hl])
    (fun _ _ => rfl)
    (fun dir sid => by
      unfold realFotEntry; cases hOld : sim.simFOT dir sid with
      | none => rfl
      | some st =>
        simp only [Option.map_some, Option.some.injEq]
        by_cases hRng : (decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
            decide (sid.idx < privRep κ)) = true
        · rw [ite_eq_left hRng, ite_eq_left hRng]
          congr 1
          · by_cases hd : dir ∈ C
            · simp [hd]
            · simp only [hd, ↓reduceIte]
              cases hSM : st.senderMsgs with
              | none => rfl
              | some _ =>
                simp only [Option.map_some, Option.some.injEq]
                have hNeRot : ¬(dir = sender ∧ sid.otId = otId ∧
                    rotIdx κ sid.block sid.idx sid.side = idx) := by
                  rintro ⟨rfl, hotEq, hrot⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng
                  have hdec' := congrArg (decodeRot κ) hrot
                  rw [decodeRot_rotIdx hRng.2] at hdec'
                  have hSidEq : sid = ⟨otId, (decodeRot κ idx).block, (decodeRot κ idx).idx,
                      (decodeRot κ idx).side⟩ := by
                    cases sid with
                    | mk o b i sd =>
                      simp only [ComOTSid.mk.injEq]
                      exact ⟨hotEq, congrArg RotCoord.block hdec',
                        congrArg RotCoord.idx hdec', congrArg RotCoord.side hdec'⟩
                  rw [hSidEq] at hOld; simp [hOld, hSM] at hSMNone
                congr 1
                · exact hAEq dir sid.otId _ false fun ⟨h1, h2, h3, _⟩ => hNeRot ⟨h1, h2, h3⟩
                · exact hAEq dir sid.otId _ true fun ⟨h1, h2, h3, _⟩ => hNeRot ⟨h1, h2, h3⟩
          · by_cases hr : (1 - dir) ∈ C
            · simp [hr]
            · dsimp only [τ'] at hB
              simp only [hr, ↓reduceIte, hB]
        · rw [ite_eq_right hRng, ite_eq_right hRng])

private theorem midKernel_senderStep_rotSend {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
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
    let next := if idx + 1 < numRots κ then SimSenderPhase.rotSend d (idx + 1) else .waitRecvRot d 0
    let sim' := (s1.setFOT sender sid st1).setSender sender otId next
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
  intro j k side sid s1 st0 st1 next sim'
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numRots κ := by simpa [hph] using hS0.idxBounds
  have hdec := decodeRot_lt hidx
  have hRotEq : rotIdx κ j k side = idx := rotIdx_decodeRot κ idx
  have hCoin0 : (track sender otId).sOpenedCoin = 0 := by simpa [hph] using hS0.sOpenedCoinEq
  have hAl1 : (track sender otId).sOpenedAlign = 1 := by simpa [hph] using hS0.sOpenedAlignEq
  have hEF : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hSMNone : ((sim.simFOT sender sid).getD {}).senderMsgs = none := by
    have h1 := hInv.fotRel.honestSenderInRange sender hs sid hot hdec.1 hdec.2 (by simp [sid, hph])
    dsimp only [sid] at h1
    rw [hph, hRotEq] at h1; simp only [senderRotLim, lt_self_iff_false, decide_false] at h1
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h1)
  have hABNone : ∀ β, sim.simABits sender otId idx β = none := fun β => by
    cases h : sim.simABits sender otId idx β
    · rfl
    · exfalso
      rcases hInv.fotRel.simABitsKnown sender hs otId hot j hdec.1 k hdec.2 side β
        (by rw [hRotEq, h]; rfl) with ⟨_, hSMs, _⟩ | ⟨hLt, _⟩
      · rw [hSMNone] at hSMs; cases hSMs
      · omega
  have hA0Lt := a0Slot_lt (c := cap κ) (oc := otCap κ) (side := side) hot hdec.1 hdec.2
  have hA1Lt := a1Slot_lt (c := cap κ) (oc := otCap κ) (side := side) hot hdec.1 hdec.2
  have hA0Ge : ¬(a0Slot (cap κ) κ otId j k side < cap κ) := by unfold a0Slot otBase; omega
  have hA1Ge : ¬(a1Slot (cap κ) κ otId j k side < cap κ) := by unfold a1Slot otBase; omega
  have hA01Ne : a0Slot (cap κ) κ otId j k side ≠ a1Slot (cap κ) κ otId j k side := by
    unfold a0Slot a1Slot; omega
  have hA0None : (sim.simHCom.hcom.bank sender).bits (a0Slot (cap κ) κ otId j k side) = none := by
    have hA0Eq : a0Slot (cap κ) κ otId j k side = otBase (cap κ) κ otId + 2 * idx := by
      unfold a0Slot; rw [hRotEq]
    have hOcc := (hInv.bankRel sender).honestScratchBits hs (a0Slot (cap κ) κ otId j k side)
      (by omega) hA0Lt false (by
        rw [hA0Eq, slotOTId_eq_of_offset (by unfold comOTStride numRots at *; omega),
          slotOff_eq_of_offset (by unfold comOTStride numRots at *; omega)]
        simp only [scratchOcc, show 2 * idx < 4 * numPairs κ by unfold numRots at hidx; omega,
          ↓reduceIte, hph, senderRotLim, show 2 * idx / 2 = idx by omega, lt_self_iff_false,
          decide_false])
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hOcc)
  have hA1None : (sim.simHCom.hcom.bank sender).bits (a1Slot (cap κ) κ otId j k side) = none := by
    have hA1Eq : a1Slot (cap κ) κ otId j k side = otBase (cap κ) κ otId + (2 * idx + 1) := by
      unfold a1Slot; rw [hRotEq]; omega
    have hOcc := (hInv.bankRel sender).honestScratchBits hs (a1Slot (cap κ) κ otId j k side)
      (by omega) hA1Lt false (by
        rw [hA1Eq, slotOTId_eq_of_offset (by unfold comOTStride numRots at *; omega),
          slotOff_eq_of_offset (by unfold comOTStride numRots at *; omega)]
        simp only [scratchOcc, show 2 * idx + 1 < 4 * numPairs κ by unfold numRots at hidx; omega,
          ↓reduceIte, hph, senderRotLim, show (2 * idx + 1) / 2 = idx by omega, lt_self_iff_false,
          decide_false])
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hOcc)
  let L0 := lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨idx, hidx⟩ false
  let L1 := lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨idx, hidx⟩ true
  have hPt : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      ((ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      (unifBool.eval.bind fun a0 => unifBool.eval.map fun a1 =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C
            (realOf C (cap κ) (otCap κ) κ sim' ideal track (L1.set (L0.set τ a0) a1)))) := by
    intro τ real
    have hPh : real.hyb.senderPhase sender otId =
        .rotSend (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d idx 0) idx := by
      simp [real, realOf, realSenderPhase, hs, hph]
    simp only [handleSenderStep, hPh, ProbOracleComp.runWith_sample_bind]
    simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hs, realSubOracle_qOT hs,
      PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    congr 1; funext a0; rw [← PMF.bind_pure_comp]; congr 1; funext a1
    refine congrArg PMF.pure (congrArg (Prod.mk _) (congrArg (packReal cap otCap κ C) ?_))
    let τ' := L1.set (L0.set τ a0) a1
    have hIndep : realOf C (cap κ) (otCap κ) κ sim ideal track τ' = real := by
      exact (realOf_lensA_indep_rotSend hInv hs hot hph hidx true a1 (L0.set τ a0)).trans
        (realOf_lensA_indep_rotSend hInv hs hot hph hidx false a0 τ)
    have hCap : (real.hcom.hcom.bank sender).cap = cap κ + otCap κ * comOTStride κ := by
      simp [real, realOf, realBank, hs, (hInv.bankRel sender).simCap]
    have hRA0None : (real.hcom.hcom.bank sender).bits (a0Slot (cap κ) κ otId j k side) = none := by
      simp [real, realOf, realBank, hs, hA0Ge, hA0None]
    have hRA1None : (real.hcom.hcom.bank sender).bits (a1Slot (cap κ) κ otId j k side) = none := by
      simp [real, realOf, realBank, hs, hA1Ge, hA1None]
    have hRSMNone : ((real.fot sender sid).getD {}).senderMsgs = none := by
      dsimp only [real, realOf, realFotEntry]
      cases hF : sim.simFOT sender sid with
      | none => rfl
      | some st =>
        simp only [hF, Option.getD_some] at hSMNone
        simp only [Option.map_some, Option.getD_some]
        split_ifs <;> simp [hSMNone]
    have hEffA0 : effA C (cap κ) κ sender otId sim' ideal (track sender otId)
        (getSlotTape τ' sender otId) idx false = a0 := by
      rw [effA_eq_rawA_of_before_align (by omega) hEF]
      simp [rawA, sim', s1, ComOTSimState.setSender, ComOTSimState.setFOT, ComOTSimState.commitSlot,
        ComOTSimState.setBank, hABNone false, hidx, τ', L1, L0, lensA, getSlotTape, hot,
        updateSlotTape_self]
    have hEffA1 : effA C (cap κ) κ sender otId sim' ideal (track sender otId)
        (getSlotTape τ' sender otId) idx true = a1 := by
      rw [effA_eq_rawA_of_before_align (by omega) hEF]
      simp [rawA, sim', s1, ComOTSimState.setSender, ComOTSimState.setFOT, ComOTSimState.commitSlot,
        ComOTSimState.setBank, hABNone true, hidx, τ', L1, L0, lensA, getSlotTape, hot,
        updateSlotTape_self]
    rw [← hIndep]
    dsimp only [realOf, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
      dirFotStepInput, ComOTHybridState.setSender]
    have hCap' : (realBank C (cap κ) (otCap κ) κ sim ideal track τ' sender).cap =
        cap κ + otCap κ * comOTStride κ :=
      (congrArg (fun x => (x.hcom.hcom.bank sender).cap) hIndep).trans hCap
    have hRA0' : (realBank C (cap κ) (otCap κ) κ sim ideal track τ' sender).bits
        (a0Slot (cap κ) κ otId j k side) = none :=
      (congrArg (fun x => (x.hcom.hcom.bank sender).bits (a0Slot (cap κ) κ otId j k side))
        hIndep).trans hRA0None
    have hRA1' : (realBank C (cap κ) (otCap κ) κ sim ideal track τ' sender).bits
        (a1Slot (cap κ) κ otId j k side) = none :=
      (congrArg (fun x => (x.hcom.hcom.bank sender).bits (a1Slot (cap κ) κ otId j k side))
        hIndep).trans hRA1None
    have hRSM' : ((realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ' sender sid).getD
        {}).senderMsgs =
        none :=
      (congrArg (fun x => ((x.fot sender sid).getD {}).senderMsgs) hIndep).trans hRSMNone
    have hA0Lt' : a0Slot (cap κ) κ otId j k side < cap κ + otCap κ * comOTStride κ := hA0Lt
    have hA1Lt' : a1Slot (cap κ) κ otId j k side < cap κ + otCap κ * comOTStride κ := hA1Lt
    have hD_j : (idx / 2 / privRep κ) = j := rfl
    have hD_k : (idx / 2 % privRep κ) = k := rfl
    have hD_s : decide (idx % 2 = 1) = side := rfl
    have hD_sid : (⟨otId, j, k, side⟩ : ComOTSid) = sid := rfl
    simp only [hD_j, hD_k, hD_s, hD_sid, hCap', hA0Lt', hA1Lt', hRA0', hRA1', hRSM', decide_true,
      Option.isNone_none, Bool.and_self, ↓reduceIte, Function.update_self,
      Function.update_of_ne hA01Ne.symm]
    have hA_sim' : ∀ s' ot' r b,
        effA C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r b =
          effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b :=
      fun s' ot' => effA_congr rfl (fun _ => by
        by_cases h1 : 1 - s' = sender
        · have hhr : rotIdx κ j k side < 2 * numPairs κ := by
            unfold numRots at hidx; rw [hRotEq]; exact hidx
          have hU1 : uSlot (cap κ) κ ot' ≠ a1Slot (cap κ) κ otId j k side := fun h => by
            have ho := congrArg (slotOff (cap κ) κ) h
            rw [show uSlot (cap κ) κ ot' = otBase (cap κ) κ ot' + 9 * numPairs κ from rfl,
              show a1Slot (cap κ) κ otId j k side =
                otBase (cap κ) κ otId + (2 * rotIdx κ j k side + 1) by unfold a1Slot; omega,
              slotOff_eq_of_offset (by unfold comOTStride; omega),
              slotOff_eq_of_offset (by unfold comOTStride; omega)] at ho
            omega
          have hU0 : uSlot (cap κ) κ ot' ≠ a0Slot (cap κ) κ otId j k side := fun h => by
            have ho := congrArg (slotOff (cap κ) κ) h
            rw [show uSlot (cap κ) κ ot' = otBase (cap κ) κ ot' + 9 * numPairs κ from rfl,
              show a0Slot (cap κ) κ otId j k side =
                otBase (cap κ) κ otId + 2 * rotIdx κ j k side from rfl,
              slotOff_eq_of_offset (by unfold comOTStride; omega),
              slotOff_eq_of_offset (by unfold comOTStride; omega)] at ho
            omega
          rw [h1]; simp only [sim', s1, ComOTSimState.setSender, ComOTSimState.setFOT,
            ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self]; update_simp
        · simp [sim', s1, ComOTSimState.setSender, ComOTSimState.setFOT,
            ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne h1])
        (fun _ _ => rfl) rfl
    have hY_sim' : ∀ s' ot' r,
        effY C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r =
          effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r :=
      fun s' ot' r => by
        unfold effY; dsimp only; split_ifs with hsC
        · have hne : s' ≠ sender := fun h => hs (h ▸ hsC)
          simp [sim', s1, ComOTSimState.setSender, ComOTSimState.setFOT,
            ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hne]
        · exact hA_sim' s' ot' r _
    have hZ_sim' : ∀ s' ot',
        effZ C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') =
          effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') := fun s' ot' =>
      funext fun j' => by
        unfold effZ effBlockY; dsimp only
        by_cases hj : j' < majWidth κ
        · simp only [hj, ↓reduceIte]
          rw [xorRange_congr fun k' _ => hY_sim' s' ot' _]
        · simp only [hj, ↓reduceIte]
    have hSS : sim'.simSender sender otId = next := by
      simp [sim', ComOTSimState.setSender]
    have hSR : sim'.simRecv = sim.simRecv := rfl
    have hSA : sim'.simHCom.andSlots = sim.simHCom.andSlots := rfl
    have hSB : sim'.simHCom.hcom.bank sender =
        { sim.simHCom.hcom.bank sender with
          bits := Function.update
            (Function.update (sim.simHCom.hcom.bank sender).bits
              (a0Slot (cap κ) κ otId j k side) (some false))
            (a1Slot (cap κ) κ otId j k side) (some false) } := by
      simp [sim', s1, ComOTSimState.setSender, ComOTSimState.setFOT, ComOTSimState.commitSlot,
        ComOTSimState.setBank]
    have hSBNe : ∀ p ≠ sender, sim'.simHCom.hcom.bank p = sim.simHCom.hcom.bank p := fun p hp => by
      simp [sim', s1, ComOTSimState.setSender, ComOTSimState.setFOT, ComOTSimState.commitSlot,
        ComOTSimState.setBank, Function.update_of_ne hp]
    change _ = realOf C (cap κ) (otCap κ) κ sim' ideal track τ'
    dsimp only [realOf]
    rw [RealFlatState.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [ComOTHybridState.mk.injEq]
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · funext s' ot'; by_cases hEq : s' = sender ∧ ot' = otId
        · obtain ⟨hsEq, hotEq⟩ := hEq; subst s'; subst ot'
          simp only [Function.update_self, realSenderPhase, hs, ↓reduceIte, hSS, next]
          have hDataEq : realSenderData C (cap κ) κ sender otId sim' ideal (track sender otId)
              (getSlotTape τ' sender otId) d (idx + 1) 0 =
              { realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
                  (getSlotTape τ' sender otId) d idx 0 with
                a0Bits := Function.update (realSenderData C (cap κ) κ sender otId sim ideal
                  (track sender otId) (getSlotTape τ' sender otId) d idx 0).a0Bits idx a0
                a1Bits := Function.update (realSenderData C (cap κ) κ sender otId sim ideal
                  (track sender otId) (getSlotTape τ' sender otId) d idx 0).a1Bits idx a1 } := by
            unfold realSenderData
            simp only [SenderOTData.mk.injEq, true_and, and_true]; refine ⟨?_, ?_⟩
            · funext r; by_cases hri : r = idx
              · subst hri; simp [hEffA0]
              · rw [Function.update_of_ne hri]
                by_cases hlt : r < idx
                · simp [hlt, show r < idx + 1 by omega, hA_sim']
                · simp [hlt, show ¬(r < idx + 1) by omega]
            · funext r; by_cases hri : r = idx
              · subst hri; simp [hEffA1]
              · rw [Function.update_of_ne hri]
                by_cases hlt : r < idx
                · simp [hlt, show r < idx + 1 by omega, hA_sim']
                · simp [hlt, show ¬(r < idx + 1) by omega]
          have hT : realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
              (getSlotTape τ' sender otId) d idx 0 =
              realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
              (getSlotTape τ sender otId) d idx 0 := by
            have hP := congrFun (congrFun (congrArg (fun x =>
                x.hyb.senderPhase) hIndep) sender) otId
            simpa [real, realOf, realSenderPhase, hs, hph] using hP
          rw [hT] at hDataEq
          by_cases hNext : idx + 1 < numRots κ
          · simp only [hNext, ↓reduceIte]
            exact congrArg (fun x => SenderOTPhase.rotSend x _) hDataEq.symm
          · have hEqN : idx + 1 = numRots κ := by omega
            simp only [hNext, ↓reduceIte]
            rw [← hEqN]
            exact congrArg (fun x => SenderOTPhase.waitRecvRot x 0) hDataEq.symm
        · have hne : s' ≠ sender ∨ ot' ≠ otId := not_and_or.mp hEq
          have hUpd : ∀ v, Function.update (fun s ot => realSenderPhase C (cap κ) κ s ot sim ideal
                (track s ot) (getSlotTape τ' s ot)) sender
              (Function.update (fun ot => realSenderPhase C (cap κ) κ sender ot sim ideal
                (track sender ot) (getSlotTape τ' sender ot)) otId v) s' ot' =
              realSenderPhase C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') :=
            fun v => by
              rcases hne with h1 | h2
              · rw [Function.update_of_ne h1]
              · by_cases hs' : s' = sender
                · subst hs'; rw [Function.update_self, Function.update_of_ne h2]
                · rw [Function.update_of_ne hs']
          rw [hUpd]; unfold realSenderPhase realSenderData; dsimp only
          have hSNe : sim'.simSender s' ot' = sim.simSender s' ot' :=
            setSender_ne (s1.setFOT sender sid st1) sender s' otId ot' next hne
          simp only [hSNe, hA_sim']
      · funext s' ot'; unfold realRecvPhase realRecvData effWire; dsimp only
        simp only [hSR, hY_sim', hZ_sim']
    · rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
      refine ⟨funext fun p => ?_, funext fun p => funext fun idD => by
        split_ifs <;> [rfl; exact congrFun (congrFun hSA.symm p) idD]⟩
      by_cases hps : p = sender
      · subst p; rw [Function.update_self]; unfold realBank
        simp only [hs, ↓reduceIte, hSB, (hInv.bankRel sender).simCap, HComState.mk.injEq,
          true_and, and_true]
        funext id; by_cases h1 : id = a1Slot (cap κ) κ otId j k side
        · subst h1
          have hSc := effScratchBit_aSlot C (cap κ) (otCap κ) κ sim' ideal track τ' sender
            (otId := otId) hdec.1 hdec.2 side true
          simp only [aSlot, ↓reduceIte, hD_j, hD_k, hRotEq, hEffA1] at hSc
          simp [hA1Ge, hSc]
        · by_cases h0 : id = a0Slot (cap κ) κ otId j k side
          · subst h0
            have hSc := effScratchBit_aSlot C (cap κ) (otCap κ) κ sim' ideal track τ' sender
              (otId := otId) hdec.1 hdec.2 side false
            simp only [aSlot, Bool.false_eq_true, ↓reduceIte, hD_j, hD_k, hRotEq, hEffA0] at hSc
            simp [hA0Ge, hSc]
          · simp only [Function.update_of_ne h1, Function.update_of_ne h0]
            by_cases hid : id < cap κ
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
      · rw [Function.update_of_ne hps, Function.update_of_ne hps]; unfold realBank
        by_cases hpC : p ∈ C
        · simp [hpC, hSBNe p hps]
        · simp only [hpC, ↓reduceIte, hSBNe p hps, HComState.mk.injEq, true_and, and_true]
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
    · funext dir sid'; by_cases hEq : dir = sender ∧ sid' = sid
      · obtain ⟨hdEq, hsEq⟩ := hEq; subst dir; subst sid'
        have hSF_self : sim'.simFOT sender sid = some st1 := by
          simp [sim', ComOTSimState.setSender, ComOTSimState.setFOT]
        have hj' : j < majWidth κ := hdec.1
        have hk' : k < privRep κ := hdec.2
        have hst1 : st1 =
            { (sim.simFOT sender sid).getD {} with senderMsgs := some ⟨false, false⟩ } := by
          simp [st1, st0, s1, ComOTSimState.commitSlot, ComOTSimState.setBank, hSMNone]
        simp only [Function.update_self, realFotEntry, hSF_self, hst1, Option.map_some,
          Option.some.injEq, sid, hot, hj', hk', decide_true, Bool.and_self, ↓reduceIte, hs,
          hRotEq, hEffA0, hEffA1]
        cases hOld : sim.simFOT sender ⟨otId, j, k, side⟩ with
        | none =>
          simp only [Option.getD_none, Option.map_none, ite_self]
        | some old =>
          simp only [Option.getD_some, Option.map_some]
      · have hne : dir ≠ sender ∨ sid' ≠ sid := not_and_or.mp hEq
        have hUpd : ∀ v,
            Function.update (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ') sender
            (Function.update (realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ' sender) sid v)
            dir sid' = realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ' dir sid' := fun v => by
          rcases hne with h1 | h2
          · rw [Function.update_of_ne h1]
          · by_cases hd : dir = sender
            · subst hd; rw [Function.update_self, Function.update_of_ne h2]
            · rw [Function.update_of_ne hd]
        rw [hUpd]; unfold realFotEntry
        have hFNe : sim'.simFOT dir sid' = sim.simFOT dir sid' :=
          setFOT_ne s1 sender dir sid sid' st1 hne
        simp only [hFNe, hA_sim']
  simp_rw [hPt]
  have hL1 : ∀ a0,
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
        unifBool.eval.map fun a1 =>
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C
              (realOf C (cap κ) (otCap κ) κ sim' ideal track (L1.set (L0.set τ a0) a1)))) =
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track (L0.set τ
            a0))) := by
    intro a0
    have hSwap : ∀ τ a1, L1.set (L0.set τ a0) a1 = L0.set (L1.set τ a1) a0 := fun τ a1 => by
      dsimp only [L0, L1, lensA]
      rw [updateSlotTape_comp, updateSlotTape_comp]; congr 1; funext t
      simp only [Function.comp_apply, SlotTape.mk.injEq, and_true]
      funext r b; by_cases hr : r = ⟨idx, hidx⟩
      · subst hr; rw [Function.update_self, Function.update_self]
        cases b <;> simp
      · simp [Function.update_of_ne hr]
    simp_rw [hSwap]
    exact L1.uniform_bind_eager fun τ =>
      ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track (L0.set τ a0)))
  calc (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
          unifBool.eval.bind fun a0 => unifBool.eval.map fun a1 =>
            ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C
                (realOf C (cap κ) (otCap κ) κ sim' ideal track (L1.set (L0.set τ a0) a1))))
      = unifBool.eval.bind fun a0 =>
          (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind fun τ =>
            unifBool.eval.map fun a1 =>
              ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
                packReal cap otCap κ C
                  (realOf C (cap κ) (otCap κ) κ sim' ideal track (L1.set (L0.set τ a0) a1))) := by
        pmf_swap
    _ = unifBool.eval.bind fun a0 =>
          (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
            ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C
                (realOf C (cap κ) (otCap κ) κ sim' ideal track (L0.set τ a0))) := by
        congr 1; funext a0; exact hL1 a0
    _ = (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind fun τ =>
          unifBool.eval.map fun a0 =>
            ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C
                (realOf C (cap κ) (otCap κ) κ sim' ideal track (L0.set τ a0))) := by
        pmf_swap
    _ = (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track τ)) :=
        L0.uniform_bind_eager fun τ =>
          ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track τ))

end Cslib.Crypto.Protocols.UC
