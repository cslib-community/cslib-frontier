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
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): Outer-Step Helpers and Early Sender Phases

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
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle (.inr (.inr (.outer nq)))).run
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
    (s : (comOTMidMachine cap otCap κ C).State) (hs : midInv cap otCap κ C s)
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
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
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
      dsimp only
      rw [hHyb]
      simp only [hp, ↓reduceIte]
      erw [ProbOracleComp.runWith_pure, PMF.pure_map]
    have hSimRun : ProbOracleComp.runWith (idealPureOracle C)
        (((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run sim) ideal =
        PMF.pure ((.inr (.inl .ack), sim), ideal) := by
      rw [hSim sim]
      simp only [hp, ↓reduceIte, map_pure]
      exact ProbOracleComp.runWith_pure _ _ _
    erw [hSimRun, PMF.pure_bind]
    dsimp only
    rw [← PMF.bind_pure_comp, hTrCor sim track hp]
    exact congrArg _ (funext hReal)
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
            simBody sim := by
        rw [hSim sim]
        simp only [hp, ↓reduceIte]
        rfl
      erw [hm, ProbOracleComp.runWith_map, PMF.bind_map]
      rfl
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
      congr 1
      funext τ
      dsimp only
      rw [← hRealSync τ, hHyb]
      simp only [hp, ↓reduceIte]
      rfl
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

/-- Pointwise `effScratchBit` equality from per-component congruences (reused across all sender
and coin/alignment `realBank` frame proofs). -/
private theorem effScratchBit_eq_of_parts {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState} {track₁ track₂ : MidTrack}
    {τ₁ τ₂ : FullTape oc κ}
    (hA : ∀ s ot r b,
      effA C c κ s ot sim₁ ideal₁ (track₁ s ot) (getSlotTape τ₁ s ot) r b =
        effA C c κ s ot sim₂ ideal₂ (track₂ s ot) (getSlotTape τ₂ s ot) r b)
    (hCS : ∀ s ot pIdx,
      effCS κ (track₁ s ot) (getSlotTape τ₁ s ot) pIdx =
        effCS κ (track₂ s ot) (getSlotTape τ₂ s ot) pIdx)
    (hB : ∀ s ot r,
      effB C κ s ot ideal₁ (track₁ s ot) (getSlotTape τ₁ s ot) r =
        effB C κ s ot ideal₂ (track₂ s ot) (getSlotTape τ₂ s ot) r)
    (hY : ∀ s ot r,
      effY C c κ s ot sim₁ ideal₁ (track₁ s ot) (getSlotTape τ₁ s ot) r =
        effY C c κ s ot sim₂ ideal₂ (track₂ s ot) (getSlotTape τ₂ s ot) r)
    (hU : ∀ s ot,
      effU s ot ideal₁ (track₁ s ot) (getSlotTape τ₁ s ot) =
        effU s ot ideal₂ (track₂ s ot) (getSlotTape τ₂ s ot))
    (hZ : ∀ s ot,
      effZ C c κ s ot sim₁ ideal₁ (track₁ s ot) (getSlotTape τ₁ s ot) =
        effZ C c κ s ot sim₂ ideal₂ (track₂ s ot) (getSlotTape τ₂ s ot))
    (p : Fin 2) (id : ℕ) :
    effScratchBit C c oc κ sim₁ ideal₁ track₁ τ₁ p id =
      effScratchBit C c oc κ sim₂ ideal₂ track₂ τ₂ p id := by
  unfold effScratchBit effScratchOff
  dsimp only
  split_ifs
  · exact hA ..
  · exact hCS ..
  · exact hB ..
  · exact hY ..
  · exact hU ..
  · exact congrFun (hZ ..) _
  · unfold effWire
    rw [hZ]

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
    unfold effU idealChoiceBit
    rw [hIdHCom, (hIdOT s ot).2.1, (hOtherTape s ot).2]
    by_cases hEq : s = sender ∧ ot = otId
    · rcases hEq with ⟨rfl, rfl⟩
      rw [hTrRecv.2.2.2.2.2.2.2.2.1, hTrRecv.2.2.2.2.2.2.2.2.2]
    · rw [hTrNe s ot (not_and_or.mp hEq)]
  have hB : ∀ s ot r, effB C κ s ot ideal' (track' s ot) (getSlotTape τ₁ s ot) r =
      effB C κ s ot ideal (track s ot) (getSlotTape τ₂ s ot) r := fun s ot r => by
    unfold effB
    dsimp only
    rw [hU s ot, (hOtherTape s ot).1]
    by_cases hEq : s = sender ∧ ot = otId
    · rcases hEq with ⟨rfl, rfl⟩
      rw [hTrRecv.1, hTrRecv.2.1, hTrRecv.2.2.1, hTrRecv.2.2.2.1,
        hTrRecv.2.2.2.2.1, hTrRecv.2.2.2.2.2.1]
    · rw [hTrNe s ot (not_and_or.mp hEq)]
  have hY : ∀ s ot r, effY C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) r =
      effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) r := fun s ot r => by
    unfold effY
    dsimp only
    rw [hB s ot r]
    split_ifs
    · rw [hFOT]
    · exact hEffA s ot r _
  have hZ : ∀ s ot, effZ C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) =
      effZ C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) := fun s ot =>
    funext fun j => by
      unfold effZ effBlockY
      dsimp only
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
    · exact funext fun _ => funext fun _ => by simp [hIdHCom]
    · exact funext fun s => funext fun ot => by simp [(hIdOT s ot).1]
    · exact funext fun s => funext fun ot => by simp [(hIdOT s ot).2.1]
    · funext s ot
      by_cases hEq : s = sender ∧ ot = otId
      · rcases hEq with ⟨rfl, rfl⟩
        simp [newPh]
      · have hne : s ≠ sender ∨ ot ≠ otId := not_and_or.mp hEq
        rw [update₂_of_ne _ sender s otId ot newPh hne]
        unfold realSenderPhase realSenderData
        dsimp only
        simp only [hSNe s ot hne, hIdHCom, (hIdOT s ot).1, hEffA, hEffCS]
    · funext s ot
      unfold realRecvPhase realRecvData effWire
      dsimp only
      simp only [hR, hIdHCom, (hIdOT s ot).2.1, (hIdOT s ot).2.2, hB, hY, hU, hZ]
  · funext dir sid
    dsimp only [real₂, realOf]
    unfold realFotEntry
    simp only [hFOT, hEffA, hB]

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
    · rcases hEq with ⟨rfl, rfl⟩
      exact hEffA τ r b
    · rw [hTrNe s ot (not_and_or.mp hEq)]
      exact effA_congr rfl (fun _ => rfl) (fun _ br => by unfold targetE; rw [hHCom, (hOT s ot).1])
        rfl r b
  have hCS : ∀ s ot pIdx,
      effCS κ (track' s ot) (getSlotTape τ s ot) pIdx =
        effCS κ (track s ot) (getSlotTape τ s ot) pIdx := fun s ot pIdx => by
    by_cases hEq : s = sender ∧ ot = otId
    · rcases hEq with ⟨rfl, rfl⟩
      exact hEffCS τ pIdx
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
  dsimp only [real, realOf]
  unfold realBank
  by_cases hpC : p ∈ C
  · simp [hpC, hSH]
  · simp only [hpC, ↓reduceIte, hSH, hHCom, HComState.mk.injEq, true_and, and_true]
    exact funext fun id => by
      simp only [effScratchBit_eq_of_parts hA hCS hB hY hU hZ p id]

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
  have hScr := effScratchBit_eq_of_parts hEffA hEffCS hB hY hU hZ
  rw [RealFlatState.mk.injEq]
  refine ⟨hHyb, ?_, hFot⟩
  rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
  refine ⟨funext fun p => ?_, by simp [real₂, realOf, hIdHCom, hAnd]⟩
  by_cases hps : p = sender
  · subst hps
    rw [Function.update_self]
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
    dsimp only [newBank, real₂, realOf]
    unfold realBank
    simp only [hs, ↓reduceIte, hIdHCom, hSCap, hSBits, hSCD, hSOD, hSAb, HComState.mk.injEq,
      true_and, and_true]
    exact funext fun id => by simp only [hScr p id]
  · rw [Function.update_of_ne hps]
    dsimp only [real₂, realOf]
    unfold realBank
    by_cases hpC : p ∈ C
    · simp [hpC, hBankNe p hps]
    · simp only [hpC, ↓reduceIte, hBankNe p hps, hIdHCom, HComState.mk.injEq, true_and, and_true]
      exact funext fun id => by simp only [hScr p id]

/-- Pointwise `realOf` equality for same `(sim, ideal)` across two `(track, τ)` pairs when
`effScratchBit` agrees on all occupied honest scratch slots (reused by `lensA`, `lensCS`, and
`openCS` proofs). -/
private theorem realOf_eq_of_scratch_occ {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track₁ track₂ : MidTrack}
    {τ₁ τ₂ : FullTape (otCap κ) κ}
    (hS : ∀ s ot, realSenderPhase C (cap κ) κ s ot sim ideal (track₁ s ot) (getSlotTape τ₁ s ot) =
      realSenderPhase C (cap κ) κ s ot sim ideal (track₂ s ot) (getSlotTape τ₂ s ot))
    (hR : ∀ s ot, realRecvPhase C (cap κ) κ s ot sim ideal (track₁ s ot) (getSlotTape τ₁ s ot) =
      realRecvPhase C (cap κ) κ s ot sim ideal (track₂ s ot) (getSlotTape τ₂ s ot))
    (hScr : ∀ p, p ∉ C → ∀ id, cap κ ≤ id → ((sim.simHCom.hcom.bank p).bits id).isSome = true →
      effScratchBit C (cap κ) (otCap κ) κ sim ideal track₁ τ₁ p id =
        effScratchBit C (cap κ) (otCap κ) κ sim ideal track₂ τ₂ p id)
    (hFot : ∀ dir sid, realFotEntry C (cap κ) (otCap κ) κ sim ideal track₁ τ₁ dir sid =
      realFotEntry C (cap κ) (otCap κ) κ sim ideal track₂ τ₂ dir sid) :
    realOf C (cap κ) (otCap κ) κ sim ideal track₁ τ₁ =
      realOf C (cap κ) (otCap κ) κ sim ideal track₂ τ₂ :=
  realOf_ext (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl hS hR (fun p => by
    unfold realBank
    by_cases hpC : p ∈ C
    · simp [hpC]
    · simp only [hpC, ↓reduceIte, HComState.mk.injEq, true_and, and_true]
      funext id
      by_cases hid : id < cap κ
      · simp [hid]
      · simp only [hid, ↓reduceIte]
        cases hBit : (sim.simHCom.hcom.bank p).bits id with
        | none => simp
        | some _ =>
          simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
          exact hScr p hpC id (Nat.le_of_not_lt hid) (by simp [hBit])) (fun _ _ => rfl) hFot

/-- Honest sender's `aSlot` occupancy equals `rotIdx < senderRotLim` (reused across `rotSend`,
`coinOpen`, and alignment proofs). -/
private theorem honest_aSlot_isSome {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId j k : ℕ} (hot : otId < otCap κ) (hj : j < majWidth κ) (hk : k < privRep κ)
    (hNAb : sim.simSender sender otId ≠ .aborted) (side β : Bool) :
    ((sim.simHCom.hcom.bank sender).bits (aSlot (cap κ) κ otId j k side β)).isSome =
      decide (rotIdx κ j k side < senderRotLim κ (sim.simSender sender otId)) := by
  have hrot := rotIdx_lt hj hk side
  have hSlotEq : aSlot (cap κ) κ otId j k side β =
      otBase (cap κ) κ otId + (2 * rotIdx κ j k side + if β then 1 else 0) := by
    cases β
    · simp [aSlot, a0Slot]
    · simp [aSlot, a1Slot]
      omega
  have hOffLt : 2 * rotIdx κ j k side + (if β then 1 else 0) < comOTStride κ := by
    unfold comOTStride numRots at *
    split_ifs <;> omega
  have hLt4 : 2 * rotIdx κ j k side + (if β then 1 else 0) < 4 * numPairs κ := by
    unfold numRots at hrot
    split_ifs <;> omega
  have hDiv : (2 * rotIdx κ j k side + if β then 1 else 0) / 2 = rotIdx κ j k side := by
    split_ifs <;> omega
  refine (hInv.bankRel sender).honestScratchBits hs _
    (by cases β <;> simp [aSlot, a0Slot, a1Slot, otBase] <;> omega)
    (by cases β <;> [exact a0Slot_lt hot hj hk; exact a1Slot_lt hot hj hk]) _ ?_
  rw [hSlotEq, slotOTId_eq_of_offset hOffLt, slotOff_eq_of_offset hOffLt]
  simp only [scratchOcc, hLt4, ↓reduceIte, hDiv]

/-- Honest sender's `cSSlot` occupancy equals `pairIdx < senderCSLim` (reused across `coinCommit`
and `coinOpen`). -/
private theorem honest_cSSlot_isSome {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId j k : ℕ} (hot : otId < otCap κ) (hj : j < majWidth κ) (hk : k < privRep κ)
    (hNAb : sim.simSender sender otId ≠ .aborted) :
    ((sim.simHCom.hcom.bank sender).bits (cSSlot (cap κ) κ otId j k)).isSome =
      decide (pairIdx κ j k < senderCSLim κ (sim.simSender sender otId)) := by
  have hp := pairIdx_lt hj hk
  have hEq : cSSlot (cap κ) κ otId j k = otBase (cap κ) κ otId + (4 * numPairs κ + pairIdx κ j k) :=
    by unfold cSSlot; omega
  have hOffLt : 4 * numPairs κ + pairIdx κ j k < comOTStride κ := by unfold comOTStride; omega
  refine (hInv.bankRel sender).honestScratchBits hs _ (by unfold cSSlot otBase; omega)
    (cSSlot_lt hot hj hk) _ ?_
  rw [hEq, slotOTId_eq_of_offset hOffLt, slotOff_eq_of_offset hOffLt]
  simp only [scratchOcc, show ¬(4 * numPairs κ + pairIdx κ j k < 4 * numPairs κ) by omega,
    show 4 * numPairs κ + pairIdx κ j k < 5 * numPairs κ by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- Any sender scratch slot (offset `< 5 * numPairs κ`, covering `a0Slot`, `a1Slot`, and `cSSlot`)
is distinct from every receiver `uSlot`. -/
private theorem uSlot_ne_of_lt_five (c κ ot' otId off : ℕ) (hoff : off < 5 * numPairs κ) :
    uSlot c κ ot' ≠ otBase c κ otId + off := fun h => by
  have ho := congrArg (slotOff c κ) h
  have h1 : 9 * numPairs κ < comOTStride κ := by
    unfold comOTStride
    omega
  have h2 : off < comOTStride κ := by
    unfold comOTStride
    omega
  rw [show uSlot c κ ot' = otBase c κ ot' + 9 * numPairs κ from rfl, slotOff_eq_of_offset h1,
    slotOff_eq_of_offset h2] at ho
  omega

private theorem honest_rotSend_smNone {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId idx : ℕ} {d : SimSenderData} (hot : otId < otCap κ)
    (hph : sim.simSender sender otId = .rotSend d idx) (hidx : idx < numRots κ) :
    ((sim.simFOT sender ⟨otId, (decodeRot κ idx).block, (decodeRot κ idx).idx,
      (decodeRot κ idx).side⟩).getD {}).senderMsgs = none := by
  have hdec := decodeRot_lt hidx
  have h1 := hInv.fotRel.honestSenderInRange sender hs
    ⟨otId, (decodeRot κ idx).block, (decodeRot κ idx).idx, (decodeRot κ idx).side⟩
    hot hdec.1 hdec.2 (by simp [hph])
  rw [hph, rotIdx_decodeRot] at h1
  simp only [senderRotLim, lt_self_iff_false, decide_false] at h1
  exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h1)

/-- Shared `realOf` frame lemma for honest sender scratch-commit transitions (`rotSend` and
`coinCommit`), handling `effY`/`effZ`, `recvPhase`, non-target `senderPhase`, and `p ≠ sender`
banks once. -/
private theorem realOf_sender_commit_step {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} (hs : sender ∉ C) {otId : ℕ} {τ : FullTape (otCap κ) κ}
    {newPh : SenderOTPhase} {newBits : ℕ → Option Bool}
    {newFot : Fin 2 → ComOTSid → Option (OTState Bool)}
    (hCR : sim'.simSentCoinR = sim.simSentCoinR)
    (hR : sim'.simRecv = sim.simRecv)
    (hAnd : sim'.simHCom.andSlots = sim.simHCom.andSlots)
    (hSNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → sim'.simSender s' ot' = sim.simSender s' ot')
    (hBNe : ∀ p ≠ sender, sim'.simHCom.hcom.bank p = sim.simHCom.hcom.bank p)
    (hBMeta : (sim'.simHCom.hcom.bank sender).cap = (sim.simHCom.hcom.bank sender).cap ∧
      (sim'.simHCom.hcom.bank sender).opened = (sim.simHCom.hcom.bank sender).opened ∧
      (sim'.simHCom.hcom.bank sender).comDelivered = (sim.simHCom.hcom.bank sender).comDelivered ∧
      (sim'.simHCom.hcom.bank sender).openDelivered = (sim.simHCom.hcom.bank sender).openDelivered ∧
      (sim'.simHCom.hcom.bank sender).aborted = (sim.simHCom.hcom.bank sender).aborted)
    (hFOT_c : ∀ s' ot' j' k' sd', s' ∈ C →
      ((sim'.simFOT s' ⟨ot', j', k', sd'⟩).getD {}).senderMsgs =
        ((sim.simFOT s' ⟨ot', j', k', sd'⟩).getD {}).senderMsgs)
    (hA : ∀ s' ot' r b,
      effA C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ s' ot') r b =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r b)
    (hPh : newPh =
      realSenderPhase C (cap κ) κ sender otId sim' ideal (track sender otId)
        (getSlotTape τ sender otId))
    (hBits : (∀ p id, effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ p id =
        effScratchBit C (cap κ) (otCap κ) κ sim' ideal track τ p id) →
      newBits = (realBank C (cap κ) (otCap κ) κ sim' ideal track τ sender).bits)
    (hFot : newFot = realFotEntry C (cap κ) (otCap κ) κ sim' ideal track τ) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let b0 := real.hcom.hcom.bank sender
    ({ hyb := real.hyb.setSender sender otId newPh
       hcom := { real.hcom with
         hcom := ⟨Function.update real.hcom.hcom.bank sender { b0 with bits := newBits }⟩ }
       fot := newFot } : RealFlatState) = realOf C (cap κ) (otCap κ) κ sim' ideal track τ := by
  have hYZ : ∀ s' ot',
      (∀ r, effY C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ s' ot') r =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r) ∧
      effZ C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ s' ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' =>
    effYZ_congr (fun _ r b => hA s' ot' r b) (fun hsC j' k' sd' => hFOT_c s' ot' j' k' sd' hsC)
      (fun _ => rfl) rfl
  have hScr : ∀ p id, effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ p id =
      effScratchBit C (cap κ) (otCap κ) κ sim' ideal track τ p id :=
    effScratchBit_eq_of_parts (fun s' ot' r b => (hA s' ot' r b).symm) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun s' ot' r => ((hYZ s' ot').1 r).symm) (fun _ _ => rfl)
      (fun s' ot' => (hYZ s' ot').2.symm)
  dsimp only [realOf, ComOTHybridState.setSender]
  rw [RealFlatState.mk.injEq]
  refine ⟨?_, ?_, hFot⟩
  · rw [ComOTHybridState.mk.injEq]
    refine ⟨rfl, rfl, rfl, hCR.symm, funext fun s' => funext fun ot' => ?_,
      funext fun s' => funext fun ot' => by
        unfold realRecvPhase realRecvData effWire
        simp only [hR, (hYZ s' ot').1, (hYZ s' ot').2]⟩
    by_cases hEq : s' = sender ∧ ot' = otId
    · rcases hEq with ⟨rfl, rfl⟩
      simpa using hPh
    · have hne := not_and_or.mp hEq
      rw [update₂_of_ne _ sender s' otId ot' newPh hne]
      unfold realSenderPhase realSenderData
      simp only [hSNe s' ot' hne, hA]
  · rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
    refine ⟨funext fun p => ?_, funext fun p => funext fun idD => by
      split_ifs <;> [rfl; exact congrFun (congrFun hAnd.symm p) idD]⟩
    by_cases hps : p = sender
    · subst p
      rw [Function.update_self]
      unfold realBank
      simp only [hs, ↓reduceIte, hBMeta.1, hBMeta.2.1, hBMeta.2.2.1, hBMeta.2.2.2.1, hBMeta.2.2.2.2,
        HComState.mk.injEq, true_and, and_true]
      simpa only [realBank, hs, ↓reduceIte] using hBits hScr
    · rw [Function.update_of_ne hps]
      unfold realBank
      by_cases hpC : p ∈ C
      · simp [hpC, hBNe p hps]
      · simp only [hpC, ↓reduceIte, hBNe p hps, HComState.mk.injEq, true_and, and_true]
        exact funext fun id => by simp only [hScr p id]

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
  have hSMNone := honest_rotSend_smNone hInv hs hot hph hidx
  have hTapeNe : ∀ s' ot', ¬(s' = sender ∧ ot' = otId) →
      getSlotTape τ' s' ot' = getSlotTape τ s' ot' := fun s' ot' hne => by
    dsimp only [τ', lensA]
    exact getSlotTape_update_of_ne τ (not_and_or.mp hne) _
  have hSameOther : ∀ s' ot',
      (getSlotTape τ' s' ot').cS = (getSlotTape τ s' ot').cS ∧
      (getSlotTape τ' s' ot').b = (getSlotTape τ s' ot').b ∧
      (getSlotTape τ' s' ot').u = (getSlotTape τ s' ot').u := fun s' ot' => by
    dsimp only [τ', lensA]
    rw [getSlotTape_update_eq]
    split_ifs <;> simp
  have hAEq : ∀ s' ot' r b, ¬(s' = sender ∧ ot' = otId ∧ r = idx ∧ b = β) →
      effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r b := by
    intro s' ot' r b hne
    by_cases hso : s' = sender ∧ ot' = otId
    · obtain ⟨rfl, rfl⟩ := hso
      rw [effA_eq_rawA_of_before_align (by omega) hEF,
        effA_eq_rawA_of_before_align (by omega) hEF]
      unfold rawA
      cases sim.simABits s' ot' r b with
      | some _ => rfl
      | none =>
        split_ifs with hrlt
        · simp only [τ', lensA, getSlotTape, hot, ↓reduceDIte, updateSlotTape_self]
          by_cases hri : r = idx
          · subst hri
            simp [Function.update_of_ne (fun hb => hne ⟨rfl, rfl, rfl, hb⟩)]
          · have hneFin : (⟨r, hrlt⟩ : Fin (numRots κ)) ≠ ⟨idx, hidx⟩ :=
              fun h => hri (congrArg Fin.val h)
            simp [Function.update_of_ne hneFin]
        · rfl
    · rw [hTapeNe s' ot' hso]
  have hU : ∀ s' ot', effU s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') =
      effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') :=
    fun s' ot' => by simp only [effU, (hSameOther s' ot').2.2]
  have hB : ∀ s' ot' r, effB C κ s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') r =
      effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r :=
    fun s' ot' r => by simp only [effB, hU, (hSameOther s' ot').2.1]
  have hYNe : ∀ s' ot' r, (s' = sender → ot' = otId → r ≠ idx) →
      effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r :=
    fun s' ot' r hne => by
      simp only [effY, hB]
      split_ifs
      · rfl
      · exact hAEq s' ot' r _ fun ⟨h1, h2, h3, _⟩ => hne h1 h2 h3
  dsimp only [τ'] at hB
  refine realOf_eq_of_scratch_occ
    (fun s' ot' => by
      unfold realSenderPhase
      by_cases hs' : s' ∈ C
      · simp [hs']
      · simp only [hs', ↓reduceIte]
        by_cases hso : s' = sender ∧ ot' = otId
        · obtain ⟨rfl, rfl⟩ := hso
          have hBit : ∀ b, (fun r => if r < idx then effA C (cap κ) κ s' ot' sim ideal
              (track s' ot') (getSlotTape τ' s' ot') r b else false) =
              (fun r => if r < idx then effA C (cap κ) κ s' ot' sim ideal (track s' ot')
                (getSlotTape τ s' ot') r b else false) := fun b => funext fun r => by
            split_ifs
            · exact hAEq s' ot' r b fun ⟨_, _, h3, _⟩ => by omega
            · rfl
          simp only [hph, realSenderData]
          congr 2
          · exact hBit false
          · exact hBit true
        · rw [hTapeNe s' ot' hso])
    (fun s' ot' => by
      unfold realRecvPhase
      by_cases hr' : (1 - s') ∈ C
      · simp [hr']
      · simp only [hr', ↓reduceIte]
        by_cases hso : s' = sender ∧ ot' = otId
        · obtain ⟨rfl, rfl⟩ := hso
          have hR := hInv.recvSlot s' hr' ot' hot
          cases hR0 : sim.simRecv s' ot' with
          | idle =>
            cases (ideal.otSlots s' ot').recvSub <;> rfl
          | aborted | done _ _ _ => rfl
          | rotChoose _ _ =>
            simp only [RecvOTPhase.rotChoose.injEq, realRecvData, RecvOTData.mk.injEq,
              Nat.not_lt_zero, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
            exact funext fun r => by simp only [hB]
          | rotRecv d' i' =>
            have hiLe : i' ≤ idx := by
              by_contra hgt
              have h1 := (hR.afterRotRecv _ hdec.1 _ hdec.2 (decodeRot κ idx).side
                (Or.inl (by simpa [hR0, hRotEq] using Nat.lt_of_not_ge hgt))).2.2
              rw [hSMNone] at h1
              cases h1
            simp only [RecvOTPhase.rotRecv.injEq, realRecvData, RecvOTData.mk.injEq,
              Nat.not_lt_zero, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
            refine ⟨funext fun r => by simp only [hB], funext fun r => ?_⟩
            split_ifs
            · exact hYNe s' ot' r fun _ _ => by omega
            · rfl
          | _ =>
            have h1 := (hR.afterRotRecv _ hdec.1 _ hdec.2 (decodeRot κ idx).side
              (Or.inl (by simp [hR0, SimRecvPhase.stage]))).2.2
            rw [hSMNone] at h1
            cases h1
        · rw [hTapeNe s' ot' hso])
    (fun p hpC id hge hsB => by
      have hlt := (hInv.bankRel p).simBitsLt id hsB
      have hidEq : id = otBase (cap κ) κ (slotOTId (cap κ) κ id) + slotOff (cap κ) κ id := by
        unfold otBase slotOTId slotOff
        have hdm := Nat.div_add_mod (id - cap κ) (comOTStride κ)
        rw [Nat.mul_comm] at hdm
        omega
      have hNoTargetZ : 9 * numPairs κ < slotOff (cap κ) κ id →
          getSlotTape τ' (1 - p) (slotOTId (cap κ) κ id) =
            getSlotTape τ (1 - p) (slotOTId (cap κ) κ id) := fun hgt => by
        by_cases hso : 1 - p = sender ∧ slotOTId (cap κ) κ id = otId
        · rcases hso with ⟨h1p, hotEq⟩
          have hR := hInv.recvSlot sender (h1p ▸ (fin2_sub_self p).symm ▸ hpC) otId hot
          have h1 := hR.recvScratchHasSender.2 ⟨slotOff (cap κ) κ id, by omega,
            Nat.mod_lt _ (by unfold comOTStride; omega), by
              rw [← h1p, fin2_sub_self, ← hotEq, ← hidEq]
              exact hsB⟩ _ hdec.1 _ hdec.2 (decodeRot κ idx).side
          rw [hSMNone] at h1
          cases h1
        · exact hTapeNe _ _ hso
      unfold effScratchBit effScratchOff
      dsimp only
      split_ifs with h1 h2 h3 h4 h5 h6
      · refine hAEq p (slotOTId (cap κ) κ id) _ _ fun ⟨hpEq, hotEq, hrEq, _⟩ => ?_
        subst hpEq
        have hOcc := (hInv.bankRel p).honestScratchBits hpC id hge hlt
          (decide (slotOff (cap κ) κ id / 2 < idx))
          (by simp only [scratchOcc, h1, ↓reduceIte, hotEq, hph, senderRotLim])
        rw [hsB] at hOcc
        simp only [hrEq, lt_self_iff_false, decide_false] at hOcc
        cases hOcc
      · unfold effCS
        rw [(hSameOther ..).1]
      · exact hB ..
      · refine hYNe (1 - p) (slotOTId (cap κ) κ id) _ fun h1p hotEq hReq => ?_
        have hR := hInv.recvSlot sender (h1p ▸ (fin2_sub_self p).symm ▸ hpC) otId hot
        have hyEq : ySlot (cap κ) κ otId (decodeRot κ idx).block (decodeRot κ idx).idx
            (decodeRot κ idx).side = id := by
          unfold ySlot
          rw [hRotEq, ← hotEq, ← hReq]
          omega
        have h1 := hR.recvScratchHasSender.1 _ hdec.1 _ hdec.2 _ (by
          rw [← h1p, fin2_sub_self, hyEq]
          exact hsB)
        rw [hSMNone] at h1
        cases h1
      · exact hU ..
      · rw [hNoTargetZ (by omega)]
      · rw [hNoTargetZ (by omega)])
    (fun dir sid => by
      unfold realFotEntry
      cases hOld : sim.simFOT dir sid with
      | none => rfl
      | some st =>
        simp only [Option.map_some, Option.some.injEq]
        by_cases hRng : (decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
            decide (sid.idx < privRep κ)) = true
        · simp only [hRng, ↓reduceIte]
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
                    cases sid
                    simpa [ComOTSid.mk.injEq] using ⟨hotEq, congrArg RotCoord.block hdec',
                      congrArg RotCoord.idx hdec', congrArg RotCoord.side hdec'⟩
                  rw [hSidEq] at hOld
                  simp [hOld, hSM] at hSMNone
                exact congrArg₂ OTMessages.mk
                  (hAEq dir sid.otId _ false fun ⟨h1, h2, h3, _⟩ => hNeRot ⟨h1, h2, h3⟩)
                  (hAEq dir sid.otId _ true fun ⟨h1, h2, h3, _⟩ => hNeRot ⟨h1, h2, h3⟩)
          · by_cases hr : (1 - dir) ∈ C
            · simp [hr]
            · simp only [hr, ↓reduceIte, hB]
        · simp only [hRng, Bool.false_eq_true, ↓reduceIte])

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
  have hSMNone : ((sim.simFOT sender sid).getD {}).senderMsgs = none :=
    honest_rotSend_smNone hInv hs hot hph hidx
  have hABNone : ∀ β, sim.simABits sender otId idx β = none := fun β => by
    cases h : sim.simABits sender otId idx β
    · rfl
    · rcases hInv.fotRel.simABitsKnown sender hs otId hot j hdec.1 k hdec.2 side β
        (hRotEq.symm ▸ h ▸ rfl) with ⟨_, hSMs, _⟩ | ⟨hLt, _⟩
      · cases hSMNone ▸ hSMs
      · omega
  have hAGe : ∀ β, ¬(aSlot (cap κ) κ otId j k side β < cap κ) := fun β => by
    cases β <;> simp [aSlot, a0Slot, a1Slot, otBase] <;> omega
  have hANone : ∀ β : Bool,
      (sim.simHCom.hcom.bank sender).bits (aSlot (cap κ) κ otId j k side β) = none := fun β => by
    simpa [hph, hRotEq, senderRotLim] using
      honest_aSlot_isSome hInv hs hot (j := j) (k := k) hdec.1 hdec.2 (by simp [hph]) side β
  let L0 := lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨idx, hidx⟩ false
  let L1 := lensA (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨idx, hidx⟩ true
  let F : FullTape (otCap κ) κ → _ := fun τ =>
    ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track τ))
  have hPt : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      ((ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      (unifBool.eval.bind fun a0 => unifBool.eval.map fun a1 => F (L1.set (L0.set τ a0) a1)) := by
    intro τ real
    let d0 := realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) d idx 0
    have hPh : real.hyb.senderPhase sender otId = .rotSend d0 idx := by
      simp [real, realOf, realSenderPhase, hs, hph, d0]
    simp only [handleSenderStep, hPh, ProbOracleComp.runWith_sample_bind]
    simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hs, realSubOracle_qOT hs,
      PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun a0 => ?_)
    rw [← PMF.bind_pure_comp]
    refine congrArg _ (funext fun a1 => congrArg PMF.pure (congrArg (Prod.mk _)
      (congrArg (packReal cap otCap κ C) ?_)))
    let τ' := L1.set (L0.set τ a0) a1
    have hIndep : realOf C (cap κ) (otCap κ) κ sim ideal track τ' = real :=
      (realOf_lensA_indep_rotSend hInv hs hot hph hidx true a1 (L0.set τ a0)).trans
        (realOf_lensA_indep_rotSend hInv hs hot hph hidx false a0 τ)
    have hCap' : (realBank C (cap κ) (otCap κ) κ sim ideal track τ' sender).cap =
        cap κ + otCap κ * comOTStride κ := by simp [realBank, hs, (hInv.bankRel sender).simCap]
    have hRA : ∀ β, (realBank C (cap κ) (otCap κ) κ sim ideal track τ' sender).bits
        (aSlot (cap κ) κ otId j k side β) = none := fun β => by
      simp [realBank, hs, hAGe β, hANone β]
    have hRA0' : (realBank C (cap κ) (otCap κ) κ sim ideal track τ' sender).bits
        (a0Slot (cap κ) κ otId j k side) = none := hRA false
    have hRA1' : (realBank C (cap κ) (otCap κ) κ sim ideal track τ' sender).bits
        (a1Slot (cap κ) κ otId j k side) = none := hRA true
    have hRSM' : ((realFotEntry C (cap κ) (otCap κ) κ sim ideal track τ' sender sid).getD
        {}).senderMsgs = none := by
      cases hF : sim.simFOT sender sid with
      | none => simp [realFotEntry, hF]
      | some st =>
        simp only [hF, Option.getD_some] at hSMNone
        simp only [realFotEntry, hF, Option.map_some, Option.getD_some]
        split_ifs <;> simp [hSMNone]
    have hEffA : ∀ β, effA C (cap κ) κ sender otId sim' ideal (track sender otId)
        (getSlotTape τ' sender otId) idx β = if β then a1 else a0 := fun β => by
      rw [effA_eq_rawA_of_before_align (by omega) hEF]
      have hNone : sim'.simABits sender otId idx β = none := hABNone β
      simp only [rawA, hNone, hidx, ↓reduceDIte, τ', L1, L0, lensA, getSlotTape, hot,
        updateSlotTape_self, Function.update_self]
      cases β <;> simp [Function.update_of_ne]
    have hBNe : ∀ p ≠ sender, sim'.simHCom.hcom.bank p = sim.simHCom.hcom.bank p := fun p hp => by
      dsimp only [sim', s1, ComOTSimState.setSender, ComOTSimState.setFOT, ComOTSimState.commitSlot,
        ComOTSimState.setBank]
      rw [Function.update_of_ne hp, Function.update_of_ne hp]
    have hBSelf : sim'.simHCom.hcom.bank sender = { sim.simHCom.hcom.bank sender with
        bits := Function.update (Function.update (sim.simHCom.hcom.bank sender).bits
          (a0Slot (cap κ) κ otId j k side) (some false))
          (a1Slot (cap κ) κ otId j k side) (some false) } := by
      dsimp only [sim', s1, ComOTSimState.setSender, ComOTSimState.setFOT, ComOTSimState.commitSlot,
        ComOTSimState.setBank]
      rw [Function.update_self, Function.update_self]
    have hRot5 : 2 * rotIdx κ j k side + 1 < 5 * numPairs κ := by
      unfold numRots at hidx
      omega
    have hA_sim' : ∀ s' ot' r b,
        effA C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r b =
          effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b :=
      fun s' ot' => effA_congr rfl (fun _ => by
        by_cases h1 : 1 - s' = sender
        · have hU0 : uSlot (cap κ) κ ot' ≠ a0Slot (cap κ) κ otId j k side :=
            uSlot_ne_of_lt_five (cap κ) κ ot' otId _ (Nat.lt_of_succ_lt hRot5)
          have hU1 : uSlot (cap κ) κ ot' ≠ a1Slot (cap κ) κ otId j k side :=
            uSlot_ne_of_lt_five (cap κ) κ ot' otId _ hRot5
          rw [h1, hBSelf]
          dsimp only
          update_simp
        · rw [hBNe _ h1])
        (fun _ _ => rfl) rfl
    rw [← hIndep]
    dsimp only [realOf, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
      dirFotStepInput, ComOTHybridState.setSender]
    simp only [show idx / 2 / privRep κ = j from rfl, show idx / 2 % privRep κ = k from rfl,
      show decide (idx % 2 = 1) = side from rfl,
      show (⟨otId, j, k, side⟩ : ComOTSid) = sid from rfl, hCap',
      a0Slot_lt (c := cap κ) (j := j) (k := k) (side := side) hot hdec.1 hdec.2,
      a1Slot_lt (c := cap κ) (j := j) (k := k) (side := side) hot hdec.1 hdec.2,
      hRA0', hRA1', hRSM', decide_true, Option.isNone_none, Bool.and_self, ↓reduceIte,
      Function.update_self, Function.update_idem,
      Function.update_of_ne (a0Slot_ne_a1Slot (cap κ) κ otId j k side).symm]
    rw [← hCap']
    refine realOf_sender_commit_step (sim := sim) (sim' := sim') hs rfl rfl rfl
      (fun s' ot' hne => setSender_ne (s1.setFOT sender sid st1) sender s' otId ot' next hne)
      hBNe (by simp only [hBSelf, and_self])
      (fun s' ot' j' k' sd' hsC => by
        rw [show sim'.simFOT s' ⟨ot', j', k', sd'⟩ = sim.simFOT s' ⟨ot', j', k', sd'⟩ from
          setFOT_ne s1 sender s' sid _ st1 (Or.inl fun h => hs (h ▸ hsC))])
      hA_sim' ?_ ?_ ?_
    · have hDataEq : realSenderData C (cap κ) κ sender otId sim' ideal (track sender otId)
          (getSlotTape τ' sender otId) d (idx + 1) 0 =
          { d0 with
            a0Bits := Function.update d0.a0Bits idx a0
            a1Bits := Function.update d0.a1Bits idx a1 } := by
        have hT := congrFun (congrFun (congrArg (fun x => x.hyb.senderPhase) hIndep) sender) otId
        simp only [real, realOf, realSenderPhase, hs, ↓reduceIte, hph,
          SenderOTPhase.rotSend.injEq, and_true] at hT
        rw [show d0 = realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ' sender otId) d idx 0 from hT.symm]
        unfold realSenderData
        simp only [SenderOTData.mk.injEq, true_and, and_true]
        refine ⟨funext fun r => ?_, funext fun r => ?_⟩ <;>
          (by_cases hri : r = idx
           · subst hri
             simp [hEffA]
           · rw [Function.update_of_ne hri]
             split_ifs <;> first | exact hA_sim' .. | rfl | omega)
      have hSimS : sim'.simSender sender otId = next := by simp [sim', ComOTSimState.setSender]
      simp only [realSenderPhase, hs, ↓reduceIte, hSimS, next]
      by_cases hNext : idx + 1 < numRots κ
      · simp only [hNext, ↓reduceIte, hDataEq]
      · simp only [hNext, ↓reduceIte]
        rw [← show idx + 1 = numRots κ by omega, hDataEq]
    · intro hScr
      funext id
      have hSc : ∀ β, effScratchBit C (cap κ) (otCap κ) κ sim' ideal track τ' sender
          (aSlot (cap κ) κ otId j k side β) = if β then a1 else a0 := fun β => by
        simpa [hRotEq, hEffA β] using effScratchBit_aSlot C (cap κ) (otCap κ) κ sim' ideal track
          τ' sender (otId := otId) (j := j) (k := k) hdec.1 hdec.2 side β
      simp only [realBank, hs, ↓reduceIte, hBSelf]
      by_cases h1 : id = a1Slot (cap κ) κ otId j k side
      · subst h1
        have hG : ¬(a1Slot (cap κ) κ otId j k side < cap κ) := hAGe true
        rw [Function.update_self, ite_eq_right hG, Function.update_self, Option.isSome_some,
          ite_eq_left rfl]
        exact congrArg some (hSc true).symm
      · by_cases h0 : id = a0Slot (cap κ) κ otId j k side
        · subst h0
          have hG : ¬(a0Slot (cap κ) κ otId j k side < cap κ) := hAGe false
          rw [Function.update_of_ne h1, Function.update_self, ite_eq_right hG,
            Function.update_of_ne h1, Function.update_self, Option.isSome_some, ite_eq_left rfl]
          exact congrArg some (hSc false).symm
        · simp only [Function.update_of_ne h1, Function.update_of_ne h0, hScr sender id]
    · funext dir sid'
      by_cases hEq : dir = sender ∧ sid' = sid
      · obtain ⟨rfl, rfl⟩ := hEq
        have hst1 : st1 =
            { (sim.simFOT dir sid).getD {} with senderMsgs := some ⟨false, false⟩ } := by
          simp [st1, st0, s1, ComOTSimState.commitSlot, ComOTSimState.setBank, hSMNone]
        have hFself : sim'.simFOT dir sid = some st1 := by
          simp [sim', ComOTSimState.setSender, ComOTSimState.setFOT]
        simp only [Function.update_self, realFotEntry, hFself, hst1, sid, hot,
          show j < majWidth κ from hdec.1, show k < privRep κ from hdec.2, decide_true,
          Bool.and_self, ↓reduceIte, hs, hRotEq, hEffA false, hEffA true]
        cases sim.simFOT dir ⟨otId, j, k, side⟩ <;> simp
      · have hne : dir ≠ sender ∨ sid' ≠ sid := not_and_or.mp hEq
        rw [update₂_of_ne _ sender dir sid sid' _ hne]
        unfold realFotEntry
        simp only [show sim'.simFOT dir sid' = sim.simFOT dir sid' from
          setFOT_ne s1 sender dir sid sid' st1 hne, hA_sim']
  have hSwap : ∀ τ a0 a1, L1.set (L0.set τ a0) a1 = L0.set (L1.set τ a1) a0 := fun τ a0 a1 => by
    simp only [L0, L1, lensA, updateSlotTape_comp]
    refine congrArg _ (funext fun t => by
      simp only [Function.comp_apply, SlotTape.mk.injEq, and_true]
      exact funext fun r => funext fun b => by
        by_cases hr : r = ⟨idx, hidx⟩
        · cases hr
          cases b <;> simp
        · simp [Function.update_of_ne hr])
  simp_rw [hPt, hSwap]
  rw [PMF.bind_comm]
  refine (congrArg (PMF.bind unifBool.eval)
    (funext fun a0 => L1.uniform_bind_eager fun τ => F (L0.set τ a0))).trans ?_
  exact (show _ = (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind fun τ =>
    unifBool.eval.map fun a0 => F (L0.set τ a0) by pmf_swap).trans (L0.uniform_bind_eager F)

end Cslib.Crypto.Protocols.UC
