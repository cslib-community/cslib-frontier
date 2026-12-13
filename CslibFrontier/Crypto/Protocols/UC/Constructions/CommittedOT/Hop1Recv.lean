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
import all CslibFrontier.Crypto.Protocols.UC.Functionality.CommittedOT
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MajorityCircuit
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Layout
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantStep
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Base
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Party
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderBase
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderMid
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1RecvBase
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1RecvHelpers
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1RecvStage1
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1RecvStage2Z
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1RecvStage2Circ

/-!
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): Master `midKernel_step_recvStep`

Dispatches `midKernel_step_recvStep` across all receiver phases by combining `Hop1RecvBase`,
`Hop1RecvStage1`, `Hop1RecvStage2Z`, and `Hop1RecvStage2Circ`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Master `midKernel_step_recvStep` -/

/-- Exact `0`-error single-step `midKernel` intertwining on outer `recvStep` queries. -/
theorem midKernel_step_recvStep (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId : ℕ) (s : (comOTMidMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s) :
    (midKernel cap otCap κ C s).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle
            (.inr (.inr (.outer (.recvStep sender otId))))).run s₁)) =
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle
          (.inr (.inr (.outer (.recvStep sender otId))))).run s)).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  refine midKernel_outer_party_dispatch (.recvStep sender otId) (1 - sender) sender otId s hs
    (handleRecvStep (cap κ) κ sender otId) (simHandleRecvStep C (cap κ) (otCap κ) κ sender otId)
    (fun _ => rfl) (fun _ => rfl)
    (fun sim track hr => by simp [updateTrack, hr])
    fun sim ideal track hInv hr s1 hSyncRun hInv1 _ _ hAnnR => ?_
  simp only [simHandleRecvStep, ProbOracleComp.runWith_bind, hSyncRun, PMF.pure_bind]
  have hTrSync : ∀ s', updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.recvStep sender otId))) sim s' track =
      updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.recvStep sender otId))) s1 s' track := fun s' =>
    updateTrack_simSyncOT_eq hInv hSyncRun (.recvStep sender otId)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  simp_rw [hTrSync]
  have hNotIdleHot : s1.simRecv sender otId ≠ .idle → otId < otCap κ := fun hne => by
    by_contra hge
    exact hne (hInv1.outOfRangeIdle sender otId (by omega)).2.1
  cases hph : s1.simRecv sender otId with
  | rotChoose d idx =>
    have hot := hNotIdleHot (by simp [hph])
    have hM := midKernel_recvStep_rotChoose hInv1 hr hot hph
    simpa only [ProbOracleComp.runWith_pure, PMF.pure_bind, updateTrack, hr, not_false_eq_true,
      hot, and_self, ↓reduceIte, updateTrackRecvStep, hph, MidTrack.set_self_eq] using hM
  | rotRecv d idx => exact midKernel_recvStep_rotRecv hInv1 hr (hNotIdleHot (by simp [hph])) hph
  | waitCoinS d idx =>
    exact midKernel_recvStep_waitCoinS hInv1 hr (hNotIdleHot (by simp [hph])) hph
  | coinSend d idx => exact midKernel_recvStep_coinSend hInv1 hr (hNotIdleHot (by simp [hph])) hph
  | auditStep d idx =>
    exact midKernel_recvStep_auditStep hInv1 hr (hNotIdleHot (by simp [hph])) hph
  | stage1Init d =>
    have hot := hNotIdleHot (by simp [hph])
    have hM := midKernel_recvStep_stage1Init hInv1 hr hot hph
    simpa only [ProbOracleComp.runWith_pure, PMF.pure_bind, updateTrack, hr, not_false_eq_true,
      hot, and_self, ↓reduceIte, updateTrackRecvStep, hph, MidTrack.set_self_eq] using hM
  | stage1Delta d idx =>
    exact midKernel_recvStep_stage1Delta hInv1 hr (hNotIdleHot (by simp [hph])) hph
  | stage2Z d j => exact midKernel_recvStep_stage2Z hInv1 hr (hNotIdleHot (by simp [hph])) hph
  | stage2Circ d g =>
    exact midKernel_recvStep_stage2Circ hInv1 hr (hNotIdleHot (by simp [hph])) hph
  | stage6OpenD d =>
    exact midKernel_recvStep_stage6OpenD hInv1 hr (hNotIdleHot (by simp [hph])) hph
  | idle =>
    have hNoSub : (ideal.otSlots sender otId).recvSub = none := by
      by_cases hot : otId < otCap κ
      · rw [← hAnnR hr hot]; exact (hInv1.recvSlot sender hr otId hot).idleIff.mp hph
      · rw [(hInv1.outOfRangeIdle sender otId (by omega)).2.2.2.2.1]
    refine recvStep_pure_pointwise (sim' := s1) (ideal' := ideal) (track' := track) (rOut := .ack)
      (by simp [ProbOracleComp.runWith_pure])
      (by simp [updateTrack, updateTrackRecvStep, hph, MidTrack.set_self_eq]) fun τ => by
        have hPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase sender otId =
            .idle := by
          simp [realOf, realRecvPhase, hr, hph, hNoSub]
        simp [handleRecvStep, hPh, ProbOracleComp.runWith_pure]
  | stage6Finish d =>
    refine recvStep_pure_pointwise (sim' := s1) (ideal' := ideal) (track' := track) (rOut := .ack)
      (by simp [ProbOracleComp.runWith_pure])
      (by simp [updateTrack, updateTrackRecvStep, hph, MidTrack.set_self_eq]) fun τ => by
        have hPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase sender otId =
            .stage6Finish (realRecvData C (cap κ) κ sender otId s1 ideal (track sender otId)
              (getSlotTape τ sender otId) d (numRots κ) (numRots κ) true
              (majWidth κ + (majCircuit κ).gates.length)) := by
          simp [realOf, realRecvPhase, hr, hph]
        simp [handleRecvStep, hPh, ProbOracleComp.runWith_pure]
  | done slot0 slot1 slotOut =>
    refine recvStep_pure_pointwise (sim' := s1) (ideal' := ideal) (track' := track) (rOut := .ack)
      (by simp [ProbOracleComp.runWith_pure])
      (by simp [updateTrack, updateTrackRecvStep, hph, MidTrack.set_self_eq]) fun τ => by
        have hPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase sender otId =
            .done slot0 slot1 slotOut ((ideal.otSlots sender otId).outputBit.getD false) := by
          simp [realOf, realRecvPhase, hr, hph]
        simp [handleRecvStep, hPh, ProbOracleComp.runWith_pure]
  | aborted =>
    refine recvStep_pure_pointwise (sim' := s1) (ideal' := ideal) (track' := track) (rOut := .ack)
      (by simp [ProbOracleComp.runWith_pure])
      (by simp [updateTrack, updateTrackRecvStep, hph, MidTrack.set_self_eq]) fun τ => by
        have hPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.recvPhase sender otId =
            .aborted := by
          simp [realOf, realRecvPhase, hr, hph]
        simp [handleRecvStep, hPh, ProbOracleComp.runWith_pure]

end Cslib.Crypto.Protocols.UC
