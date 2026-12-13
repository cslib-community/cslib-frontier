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
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantRecvBase
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Base
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Party
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SubFot
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderBase
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderMid
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderDet
import CslibFrontier.Tactic.UpdateSimp

/-!
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): Receiver Frame Helpers & Early Receiver Phases

Proves shared receiver `realOf` frame lemmas and exact `0`-error single-step `midKernel`
intertwining for the early `recvStep` phases (`rotChoose`, `rotRecv`, `waitCoinS`, `coinSend`,
and `auditStep`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Shared receiver frame helpers -/

/-- The Stage-1 mask slot `uSlot c κ ot'` is disjoint from every in-range ROT `bSlot`. -/
theorem uSlot_ne_bSlot {c κ ot' otId j k : ℕ} {side : Bool}
    (hrot : rotIdx κ j k side < numRots κ) :
    uSlot c κ ot' ≠ bSlot c κ otId j k side := by
  intro h
  have hS := congrArg (slotOff c κ) h
  have hL : uSlot c κ ot' = otBase c κ ot' + 9 * numPairs κ := rfl
  have hR : bSlot c κ otId j k side =
      otBase c κ otId + (5 * numPairs κ + 2 * rotIdx κ j k side) := by
    unfold bSlot
    omega
  rw [hL, hR, slotOff_eq_of_offset (by unfold comOTStride; omega),
    slotOff_eq_of_offset (by unfold numRots at hrot; unfold comOTStride; omega)] at hS
  unfold numRots at hrot
  omega

private theorem uSlot_ne_ySlot {c κ ot' otId j k : ℕ} {side : Bool}
    (hrot : rotIdx κ j k side < numRots κ) :
    uSlot c κ ot' ≠ ySlot c κ otId j k side := by
  intro h
  have hS := congrArg (slotOff c κ) h
  have hL : uSlot c κ ot' = otBase c κ ot' + 9 * numPairs κ := rfl
  have hR : ySlot c κ otId j k side =
      otBase c κ otId + (5 * numPairs κ + (2 * rotIdx κ j k side + 1)) := by
    unfold ySlot
    omega
  rw [hL, hR, slotOff_eq_of_offset (by unfold comOTStride; omega),
    slotOff_eq_of_offset (by unfold numRots at hrot; unfold comOTStride; omega)] at hS
  unfold numRots at hrot
  omega

private theorem recv_queryCommit_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} (slot : ℕ) (τ : FullTape (otCap κ) κ) :
    (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput (1 - sender)
        (.queryCommit slot) =
      (if (sim.simHCom.hcom.bank sender).comDelivered slot then some (.committed slot)
       else if (sim.simHCom.hcom.bank sender).aborted then some .aborted else none,
       (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := by
  have h := realBank_sender_queryCommit_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
    (sim := sim) (ideal := ideal) (track := track) (sender := 1 - sender) slot τ
  rwa [fin2_sub_self] at h

private theorem lensB_tape_props {oc κ : ℕ} {sender : Fin 2} {ot : Fin oc}
    {r₁ : Fin (numRots κ)} {v : Bool} (τ : FullTape oc κ) :
    let τ' := (lensB sender ot r₁).set τ v
    (∀ s' ot', s' ≠ sender ∨ ot' ≠ ot.val → getSlotTape τ s' ot' = getSlotTape τ' s' ot') ∧
    ((getSlotTape τ sender ot.val).a = (getSlotTape τ' sender ot.val).a ∧
      (getSlotTape τ sender ot.val).cS = (getSlotTape τ' sender ot.val).cS ∧
      (getSlotTape τ sender ot.val).u = (getSlotTape τ' sender ot.val).u) :=
  ⟨fun _ _ hne => by dsimp only [lensB]; exact (getSlotTape_update_of_ne τ hne _).symm,
    by simp [lensB, getSlotTape, ot.isLt, updateSlotTape_self],
    by simp [lensB, getSlotTape, ot.isLt, updateSlotTape_self],
    by simp [lensB, getSlotTape, ot.isLt, updateSlotTape_self]⟩

private theorem recv_commit_scratch_eff_eq {C : Finset (Fin 2)} {c κ : ℕ}
    {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack} {oc : ℕ}
    (τ' : FullTape oc κ)
    (hAB : sim'.simABits = sim.simABits)
    (hBankU : ∀ s' ot', (sim'.simHCom.hcom.bank (1 - s')).bits (uSlot c κ ot') =
      (sim.simHCom.hcom.bank (1 - s')).bits (uSlot c κ ot'))
    (hSM : ∀ s' sid', ((sim'.simFOT s' sid').getD {}).senderMsgs =
      ((sim.simFOT s' sid').getD {}).senderMsgs) :
    (∀ s' ot' r' b',
      effA C c κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r' b' =
        effA C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r' b') ∧
    (∀ s' ot' r',
      effY C c κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r' =
        effY C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r') ∧
    (∀ s' ot',
      effZ C c κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') =
        effZ C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot')) := by
  have hA : ∀ s' ot' r' b',
      effA C c κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r' b' =
        effA C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r' b' :=
    fun s' ot' => effA_congr (sim₁ := sim') (sim₂ := sim) (congrFun (congrFun hAB s') ot')
      (fun _ => hBankU s' ot') (fun _ _ => rfl) rfl
  have hY : ∀ s' ot' r',
      effY C c κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r' =
        effY C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r' :=
    fun s' ot' r' => by
      unfold effY
      dsimp only
      split_ifs
      · rw [hSM]
      · exact hA ..
  have hZ : ∀ s' ot',
      effZ C c κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') =
        effZ C c κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') :=
    fun s' ot' => funext fun j' => by
      unfold effZ effBlockY
      dsimp only
      by_cases hj' : j' < majWidth κ
      · simp only [hj', ↓reduceIte]
        rw [xorRange_congr fun k' _ => hY s' ot' _]
      · simp only [hj', ↓reduceIte]
  exact ⟨hA, hY, hZ⟩

private theorem recvStep_pure_pointwise {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState} {track track' : MidTrack}
    {sender : Fin 2} {otId : ℕ} {rOut : ComOTNetR}
    {simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState)}
    (hRun : ProbOracleComp.runWith (idealPureOracle C) simComp ideal =
      PMF.pure ((rOut, sim'), ideal'))
    (hTr : updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.recvStep sender otId))) sim sim' track = track')
    (hReal : ∀ τ : FullTape (otCap κ) κ,
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId
            (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb)
          ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom,
           (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot)).map
        (fun ((r, hyb'), (hcom', fot')) =>
          ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      PMF.pure ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ))) :
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((r, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.recvStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  rw [hRun, PMF.pure_bind]
  dsimp only
  rw [hTr]
  erw [← PMF.bind_pure_comp]
  congr 1
  funext τ
  exact hReal τ

private theorem effA_congr_fields {C : Finset (Fin 2)} {c κ : ℕ} {s : Fin 2} {ot : ℕ}
    {sim₁ sim₂ : ComOTSimState} {ideal₁ ideal₂ : ComOTState}
    {tr₁ tr₂ : SlotTrack} {t₁ t₂ : SlotTape κ}
    (hAB : sim₁.simABits s ot = sim₂.simABits s ot)
    (hU : (sim₁.simHCom.hcom.bank (1 - s)).bits (uSlot c κ ot) =
      (sim₂.simHCom.hcom.bank (1 - s)).bits (uSlot c κ ot))
    (hHCom : ideal₁.hcomAnd = ideal₂.hcomAnd)
    (hSSub : (ideal₁.otSlots s ot).senderSub = (ideal₂.otSlots s ot).senderSub)
    (hCS : tr₁.sCS = tr₂.sCS) (hCR : tr₁.sCR = tr₂.sCR) (hDel : tr₁.sDelta = tr₂.sDelta)
    (hA0 : tr₁.sAlign0 = tr₂.sAlign0) (hA1 : tr₁.sAlign1 = tr₂.sAlign1)
    (hDB : tr₁.sDBit = tr₂.sDBit) (hE0 : tr₁.sE0 = tr₂.sE0) (hE1 : tr₁.sE1 = tr₂.sE1)
    (hOAl : tr₁.sOpenedAlign = tr₂.sOpenedAlign) (hOE : tr₁.sOpenedE = tr₂.sOpenedE)
    (hPiv : tr₁.pivot = tr₂.pivot) (hTA : t₁.a = t₂.a) (r : ℕ) (b : Bool) :
    effA C c κ s ot sim₁ ideal₁ tr₁ t₁ r b = effA C c κ s ot sim₂ ideal₂ tr₂ t₂ r b := by
  have hraw : ∀ r' b', rawA sim₁ κ s ot t₁ r' b' = rawA sim₂ κ s ot t₂ r' b' := fun r' b' => by
    unfold rawA
    rw [hAB, hTA]
  have hsurv : ∀ j k, trSurv κ tr₁ j k = trSurv κ tr₂ j k := fun j k => by
    unfold trSurv
    rw [hCS, hCR]
  have hpiv : ∀ j, pivOf C s tr₁ j = pivOf C s tr₂ j := fun j => by
    unfold pivOf
    rw [hPiv]
  have hbo : ∀ j br, blockOthers C κ s ot sim₁ tr₁ t₁ j br =
      blockOthers C κ s ot sim₂ tr₂ t₂ j br := fun j br =>
    xorRange_congr fun k _ => by
      rw [hpiv, hsurv, hDel]
      split_ifs
      · rfl
      · exact hraw _ _
  have htarg : ∀ br, targetE s ot ideal₁ tr₁ br = targetE s ot ideal₂ tr₂ br := fun br => by
    unfold targetE
    rw [hHCom, hSSub, hDB, hE0, hE1]
  have hb0 : ∀ br, block0Val C κ s ot sim₁ ideal₁ tr₁ t₁ br =
      block0Val C κ s ot sim₂ ideal₂ tr₂ t₂ br := fun br => by
    unfold block0Val
    dsimp only
    rw [hOE]
    split_ifs
    · exact htarg br
    · rw [hbo 0 br, hpiv 0]
      congr 1
      cases pivOf C s tr₂ 0 with
      | none => rfl
      | some k0 =>
        dsimp only
        rw [hsurv, hDel]
        exact hraw _ _
  unfold effA
  cases decodeRot κ r with
  | mk j k side =>
    dsimp only
    rw [hsurv, hpiv, hDel, hU, hOAl, hOE, hA0, hA1]
    split_ifs <;> first | exact hraw _ _ | rw [htarg, hbo] | rw [hb0, hbo]

private theorem runWith_recv_abort {C : Finset (Fin 2)} {sim : ComOTSimState}
    {ideal : ComOTState} (sender : Fin 2) (otId : ℕ) :
    ProbOracleComp.runWith (idealPureOracle C) (do
      let _ ← queryNet (.inr (.abortOT sender otId (1 - sender)))
      return (ComOTNetR.ack, sim.setRecv sender otId .aborted)) ideal =
      PMF.pure ((.ack, sim.setRecv sender otId .aborted),
        (ideal.stepBackdoor (.abortOT sender otId (1 - sender))).2) := by
  rw [ProbOracleComp.runWith_bind]
  erw [ProbOracleComp.runWith_query]
  simp [idealPureOracle, routedPure_inr, ProbOracleComp.runWith_pure]

private theorem effA_cs_y_congr {C : Finset (Fin 2)} {c oc κ : ℕ}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState} {track track' : MidTrack}
    {sender : Fin 2} {otId : ℕ} (τ₁ τ₂ : FullTape oc κ)
    (hAB : sim'.simABits = sim.simABits)
    (hBitsEq : ∀ q, (sim'.simHCom.hcom.bank q).bits = (sim.simHCom.hcom.bank q).bits)
    (hFOT : sim'.simFOT = sim.simFOT)
    (hIdHCom : ideal'.hcomAnd = ideal.hcomAnd)
    (hIdOT : ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub)
    (hTrNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → track' s ot = track s ot)
    (hTrSend : (track' sender otId).sCS = (track sender otId).sCS ∧
      (track' sender otId).sCR = (track sender otId).sCR ∧
      (track' sender otId).sDelta = (track sender otId).sDelta ∧
      (track' sender otId).sAlign0 = (track sender otId).sAlign0 ∧
      (track' sender otId).sAlign1 = (track sender otId).sAlign1 ∧
      (track' sender otId).sDBit = (track sender otId).sDBit ∧
      (track' sender otId).sE0 = (track sender otId).sE0 ∧
      (track' sender otId).sE1 = (track sender otId).sE1 ∧
      (track' sender otId).sOpenedCoin = (track sender otId).sOpenedCoin ∧
      (track' sender otId).sOpenedAlign = (track sender otId).sOpenedAlign ∧
      (track' sender otId).sOpenedE = (track sender otId).sOpenedE ∧
      (track' sender otId).pivot = (track sender otId).pivot)
    (hEffB : ∀ s ot r,
      effB C κ s ot ideal' (track' s ot) (getSlotTape τ₁ s ot) r =
        effB C κ s ot ideal (track s ot) (getSlotTape τ₂ s ot) r)
    (hOtherTape : ∀ s ot,
      (getSlotTape τ₁ s ot).a = (getSlotTape τ₂ s ot).a ∧
      (getSlotTape τ₁ s ot).cS = (getSlotTape τ₂ s ot).cS) :
    (∀ s ot r' b,
      effA C c κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) r' b =
        effA C c κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) r' b) ∧
    (∀ s ot p,
      effCS κ (track' s ot) (getSlotTape τ₁ s ot) p =
        effCS κ (track s ot) (getSlotTape τ₂ s ot) p) ∧
    (∀ s ot r',
      effY C c κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) r' =
        effY C c κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) r') := by
  have hA : ∀ s ot r' b,
      effA C c κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) r' b =
        effA C c κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) r' b := fun s ot r' b => by
    by_cases h : s = sender ∧ ot = otId
    · rcases h with ⟨rfl, rfl⟩
      exact effA_congr_fields (by rw [hAB]) (by rw [hBitsEq]) hIdHCom (hIdOT s ot)
        hTrSend.1 hTrSend.2.1 hTrSend.2.2.1 hTrSend.2.2.2.1 hTrSend.2.2.2.2.1
        hTrSend.2.2.2.2.2.1 hTrSend.2.2.2.2.2.2.1 hTrSend.2.2.2.2.2.2.2.1
        hTrSend.2.2.2.2.2.2.2.2.2.1 hTrSend.2.2.2.2.2.2.2.2.2.2.1 hTrSend.2.2.2.2.2.2.2.2.2.2.2
        (hOtherTape s ot).1 r' b
    · have htr := hTrNe s ot (not_and_or.mp h)
      exact effA_congr_fields (by rw [hAB]) (by rw [hBitsEq]) hIdHCom (hIdOT s ot)
        (congrArg SlotTrack.sCS htr) (congrArg SlotTrack.sCR htr) (congrArg SlotTrack.sDelta htr)
        (congrArg SlotTrack.sAlign0 htr) (congrArg SlotTrack.sAlign1 htr)
        (congrArg SlotTrack.sDBit htr) (congrArg SlotTrack.sE0 htr) (congrArg SlotTrack.sE1 htr)
        (congrArg SlotTrack.sOpenedAlign htr) (congrArg SlotTrack.sOpenedE htr)
        (congrArg SlotTrack.pivot htr) (hOtherTape s ot).1 r' b
  have hCS : ∀ s ot p,
      effCS κ (track' s ot) (getSlotTape τ₁ s ot) p =
        effCS κ (track s ot) (getSlotTape τ₂ s ot) p := fun s ot p => by
    unfold effCS
    rw [(hOtherTape s ot).2]
    by_cases h : s = sender ∧ ot = otId
    · rcases h with ⟨rfl, rfl⟩
      rw [hTrSend.1, hTrSend.2.2.2.2.2.2.2.2.1]
    · rw [hTrNe s ot (not_and_or.mp h)]
  refine ⟨hA, hCS, fun s ot r' => ?_⟩
  unfold effY
  dsimp only
  rw [hEffB s ot r']
  split_ifs
  · rw [hFOT]
  · exact hA s ot r' _

private theorem realOf_recv_open_phase {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState} {track track' : MidTrack}
    {sender : Fin 2} (hr : (1 - sender) ∉ C) {otId : ℕ}
    (hFOT : sim'.simFOT = sim.simFOT) (hAB : sim'.simABits = sim.simABits)
    (hCR : sim'.simSentCoinR = sim.simSentCoinR) (hS : sim'.simSender = sim.simSender)
    (hRNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → sim'.simRecv s ot = sim.simRecv s ot)
    (hBankNe : ∀ q ≠ (1 - sender), sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q)
    (hBankSelf : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with
        opened := (sim'.simHCom.hcom.bank (1 - sender)).opened })
    (hAnd : sim'.simHCom.andSlots = sim.simHCom.andSlots)
    (hIdHCom : ideal'.hcomAnd = ideal.hcomAnd)
    (hIdOT : ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub ∧
      (ideal'.otSlots s ot).recvSub = (ideal.otSlots s ot).recvSub ∧
      (ideal'.otSlots s ot).outputBit = (ideal.otSlots s ot).outputBit)
    (hTrNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → track' s ot = track s ot)
    (hTrSend : (track' sender otId).sCS = (track sender otId).sCS ∧
      (track' sender otId).sCR = (track sender otId).sCR ∧
      (track' sender otId).sDelta = (track sender otId).sDelta ∧
      (track' sender otId).sAlign0 = (track sender otId).sAlign0 ∧
      (track' sender otId).sAlign1 = (track sender otId).sAlign1 ∧
      (track' sender otId).sDBit = (track sender otId).sDBit ∧
      (track' sender otId).sE0 = (track sender otId).sE0 ∧
      (track' sender otId).sE1 = (track sender otId).sE1 ∧
      (track' sender otId).sOpenedCoin = (track sender otId).sOpenedCoin ∧
      (track' sender otId).sOpenedAlign = (track sender otId).sOpenedAlign ∧
      (track' sender otId).sOpenedE = (track sender otId).sOpenedE ∧
      (track' sender otId).pivot = (track sender otId).pivot)
    (τ₁ τ₂ : FullTape (otCap κ) κ)
    (hEffB : ∀ s ot r,
      effB C κ s ot ideal' (track' s ot) (getSlotTape τ₁ s ot) r =
        effB C κ s ot ideal (track s ot) (getSlotTape τ₂ s ot) r)
    (hEffU : ∀ s ot,
      effU s ot ideal' (track' s ot) (getSlotTape τ₁ s ot) =
        effU s ot ideal (track s ot) (getSlotTape τ₂ s ot))
    (hEffZ : ∀ s ot,
      effZ C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) =
        effZ C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot))
    (hOtherTape : ∀ s ot,
      (getSlotTape τ₁ s ot).a = (getSlotTape τ₂ s ot).a ∧
      (getSlotTape τ₁ s ot).cS = (getSlotTape τ₂ s ot).cS) :
    let r := 1 - sender
    let real₂ := realOf C (cap κ) (otCap κ) κ sim ideal track τ₂
    let newPh := realRecvPhase C (cap κ) κ sender otId sim' ideal'
      (track' sender otId) (getSlotTape τ₁ sender otId)
    let newBank := { real₂.hcom.hcom.bank r with
      opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
        else (sim'.simHCom.hcom.bank r).opened l }
    realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ₁ =
      { real₂ with
        hyb := real₂.hyb.setRecv sender otId newPh
        hcom := { real₂.hcom with
          hcom := { bank := Function.update real₂.hcom.hcom.bank r newBank } } } := by
  intro r real₂ newPh newBank
  have hBitsEq : ∀ q,
      (sim'.simHCom.hcom.bank q).bits = (sim.simHCom.hcom.bank q).bits := fun q => by
    by_cases hqr : q = r
    · subst hqr
      rw [hBankSelf]
    · rw [hBankNe q hqr]
  obtain ⟨hA, hCS, hY⟩ := effA_cs_y_congr τ₁ τ₂ hAB hBitsEq hFOT hIdHCom
    (fun s ot => (hIdOT s ot).1) hTrNe hTrSend hEffB hOtherTape
  have hBitsScr : ∀ p, (fun id => if id < cap κ then (ideal'.hcomAnd.hcom.bank p).bits id
      else if ((sim.simHCom.hcom.bank p).bits id).isSome then
        some (effScratchBit C (cap κ) (otCap κ) κ sim' ideal' track' τ₁ p id) else none) =
      (fun id => if id < cap κ then (ideal.hcomAnd.hcom.bank p).bits id
      else if ((sim.simHCom.hcom.bank p).bits id).isSome then
        some (effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ₂ p id) else none) := fun p => by
    funext id
    by_cases hid : id < cap κ
    · simp [hid, hIdHCom]
    · simp only [hid, ↓reduceIte]
      cases (sim.simHCom.hcom.bank p).bits id
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
        unfold effScratchBit effScratchOff
        dsimp only
        split_ifs
        · exact hA ..
        · exact hCS ..
        · exact hEffB ..
        · exact hY ..
        · exact hEffU ..
        · exact congrFun (hEffZ ..) _
        · unfold effWire
          rw [hEffZ]
  dsimp only [real₂, realOf, ComOTHybridState.setRecv]
  rw [RealFlatState.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [ComOTHybridState.mk.injEq]
    refine ⟨?_, ?_, ?_, hCR, ?_, ?_⟩
    · funext p id
      simp [hIdHCom]
    · funext s ot
      simp [(hIdOT s ot).1]
    · funext s ot
      simp [(hIdOT s ot).2.1]
    · funext s ot
      have hmkS : ∀ d nR nP,
          realSenderData C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) d nR nP =
            realSenderData C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) d nR nP :=
        fun d nR nP => by
          unfold realSenderData
          simp only [hIdHCom, hA, hCS]
      unfold realSenderPhase
      simp only [hS, (hIdOT s ot).1, hmkS]
    · funext s ot
      by_cases hEq : s = sender ∧ ot = otId
      · rcases hEq with ⟨rfl, rfl⟩
        simp [newPh]
      · have hne : s ≠ sender ∨ ot ≠ otId := not_and_or.mp hEq
        have hUpd : Function.update (fun s ot => realRecvPhase C (cap κ) κ s ot sim ideal
              (track s ot) (getSlotTape τ₂ s ot)) sender
            (Function.update (fun ot => realRecvPhase C (cap κ) κ sender ot sim ideal
              (track sender ot) (getSlotTape τ₂ sender ot)) otId newPh) s ot =
            realRecvPhase C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) :=
          update₂_of_ne _ sender s otId ot _ hne
        rw [hUpd]
        have hmkR : ∀ d nb ny hu nw,
            realRecvData C (cap κ) κ s ot sim' ideal' (track' s ot) (getSlotTape τ₁ s ot) d nb ny hu
              nw =
              realRecvData C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot) d nb ny hu
                nw :=
          fun d nb ny hu nw => by
            unfold realRecvData effWire
            simp only [hIdHCom, hEffB, hY, hEffU, hEffZ]
        unfold realRecvPhase
        simp only [hRNe s ot hne, (hIdOT s ot).2.1, (hIdOT s ot).2.2, hmkR]
  · rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
    refine ⟨funext fun p => ?_, by simp [hIdHCom, hAnd]⟩
    by_cases hpr : p = r
    · subst hpr
      rw [Function.update_self]
      dsimp only [newBank, real₂, realOf]
      unfold realBank
      rw [hBankSelf]
      simp only [r, hr, ↓reduceIte, hIdHCom, HComState.mk.injEq, true_and, and_true]
      simpa [hIdHCom] using hBitsScr r
    · rw [Function.update_of_ne hpr]
      unfold realBank
      by_cases hpC : p ∈ C
      · simp [hpC, hBankNe p hpr]
      · simp only [hpC, ↓reduceIte, hBankNe p hpr, hIdHCom, HComState.mk.injEq, true_and, and_true]
        simpa [hIdHCom] using hBitsScr p
  · funext dir sid
    unfold realFotEntry
    simp only [hFOT, hA, hEffB]

private theorem realOf_recv_phase_only {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal ideal' : ComOTState} {track track' : MidTrack}
    {sender : Fin 2} (hr : (1 - sender) ∉ C) (otId : ℕ) (nextPh : SimRecvPhase)
    (hHCom : ideal'.hcomAnd = ideal.hcomAnd)
    (hOT : ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub ∧
      (ideal'.otSlots s ot).recvSub = (ideal.otSlots s ot).recvSub ∧
      (ideal'.otSlots s ot).outputBit = (ideal.otSlots s ot).outputBit)
    (hTrNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → track' s ot = track s ot)
    (hTrSend : (track' sender otId).sCS = (track sender otId).sCS ∧
      (track' sender otId).sCR = (track sender otId).sCR ∧
      (track' sender otId).sDelta = (track sender otId).sDelta ∧
      (track' sender otId).sAlign0 = (track sender otId).sAlign0 ∧
      (track' sender otId).sAlign1 = (track sender otId).sAlign1 ∧
      (track' sender otId).sDBit = (track sender otId).sDBit ∧
      (track' sender otId).sE0 = (track sender otId).sE0 ∧
      (track' sender otId).sE1 = (track sender otId).sE1 ∧
      (track' sender otId).sOpenedCoin = (track sender otId).sOpenedCoin ∧
      (track' sender otId).sOpenedAlign = (track sender otId).sOpenedAlign ∧
      (track' sender otId).sOpenedE = (track sender otId).sOpenedE ∧
      (track' sender otId).pivot = (track sender otId).pivot)
    (τ₁ τ₂ : FullTape (otCap κ) κ)
    (hEffB : ∀ s ot r,
      effB C κ s ot ideal' (track' s ot) (getSlotTape τ₁ s ot) r =
        effB C κ s ot ideal (track s ot) (getSlotTape τ₂ s ot) r)
    (hEffU : ∀ s ot,
      effU s ot ideal' (track' s ot) (getSlotTape τ₁ s ot) =
        effU s ot ideal (track s ot) (getSlotTape τ₂ s ot))
    (hEffZ : ∀ s ot,
      effZ C (cap κ) κ s ot (sim.setRecv sender otId nextPh) ideal' (track' s ot)
          (getSlotTape τ₁ s ot) =
        effZ C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ₂ s ot))
    (hOtherTape : ∀ s ot,
      (getSlotTape τ₁ s ot).a = (getSlotTape τ₂ s ot).a ∧
      (getSlotTape τ₁ s ot).cS = (getSlotTape τ₂ s ot).cS) :
    let sim' := sim.setRecv sender otId nextPh
    let real₂ := realOf C (cap κ) (otCap κ) κ sim ideal track τ₂
    let newPh := realRecvPhase C (cap κ) κ sender otId sim' ideal'
      (track' sender otId) (getSlotTape τ₁ sender otId)
    realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ₁ =
      { real₂ with hyb := real₂.hyb.setRecv sender otId newPh } := by
  have hOpen := realOf_recv_open_phase (sim := sim) (sim' := sim.setRecv sender otId nextPh)
    (ideal := ideal) (ideal' := ideal') (track := track) (track' := track') hr rfl rfl rfl rfl
    (fun s ot hne => setRecv_ne sim sender s otId ot nextPh hne) (fun _ _ => rfl) rfl rfl
    hHCom hOT hTrNe hTrSend τ₁ τ₂ hEffB hEffU hEffZ hOtherTape
  have hBankEq : Function.update (realOf C (cap κ) (otCap κ) κ sim ideal track τ₂).hcom.hcom.bank
      (1 - sender) { (realOf C (cap κ) (otCap κ) κ sim ideal track τ₂).hcom.hcom.bank (1 - sender)
        with opened := fun l => if l.all (· < cap κ) then
          (ideal.hcomAnd.hcom.bank (1 - sender)).opened l
          else (sim.simHCom.hcom.bank (1 - sender)).opened l } =
      (realOf C (cap κ) (otCap κ) κ sim ideal track τ₂).hcom.hcom.bank := by
    funext p
    by_cases hp : p = 1 - sender
    · subst hp
      simp [realOf, realBank, hr]
    · exact Function.update_of_ne hp _ _
  dsimp only at hOpen
  erw [hBankEq] at hOpen
  exact hOpen

private theorem realOf_recv_abort {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} (hr : (1 - sender) ∉ C) (otId : ℕ) (τ : FullTape (otCap κ) κ) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let ideal' := (ideal.stepBackdoor (.abortOT sender otId (1 - sender))).2
    realOf C (cap κ) (otCap κ) κ (sim.setRecv sender otId .aborted) ideal' track τ =
      { real with hyb := real.hyb.setRecv sender otId .aborted } := by
  intro real ideal'
  have hM := ideal_abortOT_meta ideal sender otId (1 - sender)
  have h := realOf_recv_phase_only (C := C) (cap := cap) (otCap := otCap) (κ := κ)
    (sim := sim) (ideal := ideal) (ideal' := ideal') (track := track) (track' := track)
    hr otId .aborted hM.1 hM.2 (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ τ τ
    (fun s ot r => by unfold effB effU idealChoiceBit; rw [hM.1, (hM.2 s ot).2.1])
    (fun s ot => by unfold effU idealChoiceBit; rw [hM.1, (hM.2 s ot).2.1])
    (fun s ot => funext fun j => by
      unfold effZ effBlockY
      dsimp only
      by_cases hj : j < majWidth κ
      · simp only [hj, ↓reduceIte]
        have hUeq : effU s ot ideal' (track s ot) (getSlotTape τ s ot) =
            effU s ot ideal (track s ot) (getSlotTape τ s ot) := by
          unfold effU idealChoiceBit
          rw [hM.1, (hM.2 s ot).2.1]
        have hYeq : ∀ k,
            effY C (cap κ) κ s ot (sim.setRecv sender otId .aborted) ideal' (track s ot)
                (getSlotTape τ s ot) (rotIdx κ j k !(track s ot).rAudSide (pairIdx κ j k)) =
              effY C (cap κ) κ s ot sim ideal (track s ot) (getSlotTape τ s ot)
                (rotIdx κ j k !(track s ot).rAudSide (pairIdx κ j k)) := fun k => by
          unfold effY effB effU idealChoiceBit
          dsimp only
          rw [hM.1, (hM.2 s ot).2.1]
          by_cases hsC : s ∈ C
          · simp only [hsC, ↓reduceIte]
            rfl
          · simp only [hsC, ↓reduceIte]
            exact effA_congr_fields rfl rfl hM.1 (hM.2 s ot).1 rfl rfl rfl rfl rfl rfl rfl rfl
              rfl rfl rfl rfl _ _
        rw [hUeq, xorRange_congr fun k _ => hYeq k]
      · simp only [hj, ↓reduceIte])
    (fun _ _ => ⟨rfl, rfl⟩)
  simpa [realRecvPhase, hr, ComOTSimState.setRecv] using h

/-- Shared `hyb` + `hcom` equality for receiver steps (`rotChoose`, `rotRecv`) that commit one
scratch slot `slot ≥ cap κ` with bit `bitVal` to `bank (1 - sender)` and advance `recvPhase`. -/
private theorem realOf_recv_commit_scratch {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId slot : ℕ} (hSlotGe : ¬(slot < cap κ)) (bitVal : Bool) (newPh : RecvOTPhase)
    (τ' : FullTape (otCap κ) κ)
    (hSlotLt : slot < (realBank C (cap κ) (otCap κ) κ sim ideal track τ' (1 - sender)).cap)
    (hBitsNone : (realBank C (cap κ) (otCap κ) κ sim ideal track τ' (1 - sender)).bits slot = none)
    (hSimS : sim'.simSender = sim.simSender) (hSimCR : sim'.simSentCoinR = sim.simSentCoinR)
    (hSimAnd : sim'.simHCom.andSlots = sim.simHCom.andSlots)
    (hRNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → sim'.simRecv s' ot' = sim.simRecv s' ot')
    (hBankR : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with
        bits := Function.update (sim.simHCom.hcom.bank (1 - sender)).bits slot (some false) })
    (hBankP : ∀ p ≠ 1 - sender, sim'.simHCom.hcom.bank p = sim.simHCom.hcom.bank p)
    (hA_sim' : ∀ s' ot' r' b',
      effA C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r' b' =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r' b')
    (hY_sim' : ∀ s' ot' r',
      effY C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') r' =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r')
    (hZ_sim' : ∀ s' ot',
      effZ C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot'))
    (hPhSelf : newPh = realRecvPhase C (cap κ) κ sender otId sim' ideal (track sender otId)
      (getSlotTape τ' sender otId))
    (hSlotBit : bitVal = effScratchBit C (cap κ) (otCap κ) κ sim' ideal track τ'
      (1 - sender) slot) :
    let real' := realOf C (cap κ) (otCap κ) κ sim ideal track τ'
    let r := 1 - sender
    real'.hyb.setRecv sender otId newPh =
      (realOf C (cap κ) (otCap κ) κ sim' ideal track τ').hyb ∧
    (real'.hcom.stepInput r (.commit slot bitVal)).2 =
      (realOf C (cap κ) (otCap κ) κ sim' ideal track τ').hcom := by
  intro real' r
  have hScrSame : ∀ p id,
      effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ' p id =
        effScratchBit C (cap κ) (otCap κ) κ sim' ideal track τ' p id := fun p id => by
    unfold effScratchBit effScratchOff
    dsimp only
    split_ifs
    · exact (hA_sim' ..).symm
    · rfl
    · rfl
    · exact (hY_sim' ..).symm
    · rfl
    · exact (congrFun (hZ_sim' ..) _).symm
    · unfold effWire
      rw [hZ_sim']
  constructor
  · dsimp only [real', realOf, ComOTHybridState.setRecv]
    rw [ComOTHybridState.mk.injEq]
    refine ⟨rfl, rfl, rfl, hSimCR.symm, ?_, ?_⟩
    · funext s' ot'
      have hmkS : ∀ d0 nR nP,
          realSenderData C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') d0
            nR nP =
            realSenderData C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') d0
              nR nP := fun d0 nR nP => by
        unfold realSenderData
        simp only [hA_sim']
      unfold realSenderPhase
      simp only [hSimS, hmkS]
    · funext s' ot'
      by_cases hEq : s' = sender ∧ ot' = otId
      · rcases hEq with ⟨rfl, rfl⟩
        simp [hPhSelf]
      · have hne : s' ≠ sender ∨ ot' ≠ otId := not_and_or.mp hEq
        have hUpd : Function.update (fun s ot => realRecvPhase C (cap κ) κ s ot sim ideal
              (track s ot) (getSlotTape τ' s ot)) sender
            (Function.update (fun ot => realRecvPhase C (cap κ) κ sender ot sim ideal
              (track sender ot) (getSlotTape τ' sender ot)) otId newPh) s' ot' =
            realRecvPhase C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') :=
          update₂_of_ne _ sender s' otId ot' _ hne
        rw [hUpd]
        have hmkR : ∀ d0 nb ny hu nw,
            realRecvData C (cap κ) κ s' ot' sim' ideal (track s' ot') (getSlotTape τ' s' ot') d0
              nb ny hu nw =
              realRecvData C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') d0
                nb ny hu nw := fun d0 nb ny hu nw => by
          unfold realRecvData effWire
          simp only [hY_sim', hZ_sim']
        unfold realRecvPhase
        simp only [hRNe s' ot' hne, hmkR]
  · dsimp only [real', realOf, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    simp only [r, hSlotLt, hBitsNone, decide_true, Option.isNone_none, Bool.and_self, ↓reduceIte]
    rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
    refine ⟨funext fun p => ?_, by funext p idD; simp only [hSimAnd]⟩
    by_cases hpr : p = r
    · subst hpr
      rw [Function.update_self]
      dsimp only [realBank]
      simp only [r, hr, ↓reduceIte, hBankR, HComState.mk.injEq, true_and, and_true]
      funext id
      by_cases hEq : id = slot
      · subst hEq
        simp [hSlotGe, hSlotBit]
      · rw [Function.update_of_ne hEq]
        by_cases hid : id < cap κ
        · simp [hid]
        · simp only [hid, ↓reduceIte, Function.update_of_ne hEq]
          cases (sim.simHCom.hcom.bank r).bits id
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            exact hScrSame r id
    · rw [Function.update_of_ne hpr]
      unfold realBank
      by_cases hpC : p ∈ C
      · simp [hpC, hBankP p hpr]
      · simp only [hpC, ↓reduceIte, hBankP p hpr, HComState.mk.injEq, true_and, and_true]
        funext id
        by_cases hid : id < cap κ
        · simp [hid]
        · simp only [hid, ↓reduceIte]
          cases (sim.simHCom.hcom.bank p).bits id
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            exact hScrSame p id

/-! ### Phase 1: Eager `rotChoose` (`lensB`) -/

private theorem realOf_lensB_indep_rotChoose {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .rotChoose d idx) (hidx : idx < numRots κ)
    (v : Bool) (τ : FullTape (otCap κ) κ) :
    realOf C (cap κ) (otCap κ) κ sim ideal track
        ((lensB sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ v) =
      realOf C (cap κ) (otCap κ) κ sim ideal track τ := by
  let τ' := (lensB sender ⟨otId, hot⟩ ⟨idx, hidx⟩).set τ v
  have hdec := decodeRot_lt hidx
  have hRotEq : rotIdx κ (decodeRot κ idx).block (decodeRot κ idx).idx
      (decodeRot κ idx).side = idx := rotIdx_decodeRot κ idx
  have hRCNone : ((sim.simFOT sender ⟨otId, (decodeRot κ idx).block, (decodeRot κ idx).idx,
      (decodeRot κ idx).side⟩).getD {}).receiverChoice = none := by
    have h1 := (hInv.fotRel.honestRecvInRange sender hr
      ⟨otId, (decodeRot κ idx).block, (decodeRot κ idx).idx, (decodeRot κ idx).side⟩
      hot hdec.1 hdec.2 (by simp [hph])).1
    rw [hph, hRotEq] at h1
    simp only [recvBLim, lt_self_iff_false, decide_false] at h1
    cases h : ((sim.simFOT sender _).getD {}).receiverChoice <;> simp [h] at h1 ⊢
  have hTP := lensB_tape_props (sender := sender) (ot := ⟨otId, hot⟩) (r₁ := ⟨idx, hidx⟩) (v := v) τ
  have hSameOther : ∀ s' ot',
      (getSlotTape τ' s' ot').a = (getSlotTape τ s' ot').a ∧
      (getSlotTape τ' s' ot').cS = (getSlotTape τ s' ot').cS ∧
      (getSlotTape τ' s' ot').u = (getSlotTape τ s' ot').u := fun s' ot' => by
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨hTP.2.1.symm, hTP.2.2.1.symm, hTP.2.2.2.symm⟩
    · rw [← hTP.1 s' ot' (not_and_or.mp h)]
      exact ⟨rfl, rfl, rfl⟩
  have hA : ∀ s' ot' r b,
      effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r b =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r b :=
    fun s' ot' => effA_congr_tapeA (hSameOther s' ot').1
  have hCS : ∀ s' ot' p, effCS κ (track s' ot') (getSlotTape τ' s' ot') p =
      effCS κ (track s' ot') (getSlotTape τ s' ot') p := fun s' ot' p => by
    unfold effCS
    rw [(hSameOther s' ot').2.1]
  have hU : ∀ s' ot', effU s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') =
      effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') := fun s' ot' => by
    unfold effU
    rw [(hSameOther s' ot').2.2]
  have hBNe : ∀ s' ot' r, (s' = sender → ot' = otId → r ≠ idx) →
      effB C κ s' ot' ideal (track s' ot') (getSlotTape τ' s' ot') r =
        effB C κ s' ot' ideal (track s' ot') (getSlotTape τ s' ot') r := by
    intro s' ot' r hne
    by_cases hso : s' = sender ∧ ot' = otId
    · rcases hso with ⟨rfl, rfl⟩
      unfold effB
      dsimp only
      rw [hU]
      split_ifs with h1 h2 hrLt
      all_goals try rfl
      all_goals
        simp only [τ', lensB, getSlotTape, hot, ↓reduceDIte, updateSlotTape_self]
        exact Function.update_of_ne (fun h => hne rfl rfl (congrArg Fin.val h)) _ _
    · rw [← hTP.1 s' ot' (not_and_or.mp hso)]
  have hYNe : ∀ s' ot' r, (s' = sender → ot' = otId → r ≠ idx) →
      effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') r =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') r :=
    fun s' ot' r hne => by
      unfold effY
      dsimp only
      rw [hBNe s' ot' r hne]
      split_ifs
      · rfl
      · exact hA ..
  change realOf C (cap κ) (otCap κ) κ sim ideal track τ' = _
  refine realOf_ext (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (fun s' ot' => by
      have hmk : ∀ d nR nP,
          realSenderData C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ' s' ot') d nR
            nP =
            realSenderData C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') d nR
              nP := fun d nR nP => by
        unfold realSenderData
        simp only [hA, hCS]
      unfold realSenderPhase
      simp only [hmk])
    (fun s' ot' => by
      unfold realRecvPhase
      by_cases hr' : (1 - s') ∈ C
      · simp [hr']
      · simp only [hr', ↓reduceIte]
        by_cases hso : s' = sender ∧ ot' = otId
        · rcases hso with ⟨rfl, rfl⟩
          simp only [hph]
          congr 1
          unfold realRecvData
          congr 1
          funext r
          split_ifs with hlt
          · exact hBNe s' ot' r fun _ _ => by omega
          · rfl
        · rw [← hTP.1 s' ot' (not_and_or.mp hso)])
    (fun p => by
      unfold realBank
      by_cases hpC : p ∈ C
      · simp [hpC]
      · simp only [hpC, ↓reduceIte, HComState.mk.injEq, true_and, and_true]
        funext id
        by_cases hid : id < cap κ
        · simp [hid]
        · simp only [hid, ↓reduceIte]
          cases hBit : (sim.simHCom.hcom.bank p).bits id
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            have hlt := (hInv.bankRel p).simBitsLt id (by simp [hBit])
            have hGe : cap κ ≤ id := by omega
            have hNoWire : ∀ (h1 : ¬slotOff (cap κ) κ id < 4 * numPairs κ)
                (h2 : ¬slotOff (cap κ) κ id < 5 * numPairs κ)
                (h3 : ¬slotOff (cap κ) κ id < 9 * numPairs κ)
                (h5 : slotOff (cap κ) κ id ≠ 9 * numPairs κ),
                getSlotTape τ' (1 - p) (slotOTId (cap κ) κ id) =
                  getSlotTape τ (1 - p) (slotOTId (cap κ) κ id) := fun h1 h2 h3 h5 => by
              by_cases hso : (1 - p) = sender ∧ slotOTId (cap κ) κ id = otId
              · rcases hso with ⟨hpEq, hotEq⟩
                have hOcc := (hInv.bankRel p).honestScratchBits hpC id hGe hlt false (by
                  simp only [scratchOcc, h1, h2, h3, h5, ↓reduceIte, hotEq, hpEq, hph,
                    recvWireLim, Nat.not_lt_zero, decide_false])
                rw [hBit] at hOcc
                cases hOcc
              · exact (hTP.1 _ _ (not_and_or.mp hso)).symm
            unfold effScratchBit effScratchOff
            dsimp only
            split_ifs with h1 h2 h3 h4 h5 h6
            · exact hA ..
            · exact hCS ..
            · refine hBNe (1 - p) (slotOTId (cap κ) κ id) _ fun hpEq hotEq hreq => ?_
              have hOcc := (hInv.bankRel p).honestScratchBits hpC id hGe hlt false (by
                simp only [scratchOcc, h1, h2, h3, h4, ↓reduceIte, hotEq, hpEq, hph, recvBLim,
                  hreq, lt_self_iff_false, decide_false])
              rw [hBit] at hOcc
              cases hOcc
            · refine hYNe (1 - p) (slotOTId (cap κ) κ id) _ fun hpEq hotEq _ => ?_
              have hOcc := (hInv.bankRel p).honestScratchBits hpC id hGe hlt false (by
                simp only [scratchOcc, h1, h2, h3, h4, ↓reduceIte, hotEq, hpEq, hph, recvYLim,
                  Nat.not_lt_zero, decide_false])
              rw [hBit] at hOcc
              cases hOcc
            · exact hU ..
            · rw [hNoWire h1 h2 h3 h5]
            · rw [hNoWire h1 h2 h3 h5])
    (fun _ _ => rfl)
    (fun dir sid => by
      unfold realFotEntry
      cases hF : sim.simFOT dir sid with
      | none => rfl
      | some st =>
        simp only [Option.map_some, Option.some.injEq]
        by_cases hRng : (decide (sid.otId < otCap κ) && decide (sid.block < majWidth κ) &&
            decide (sid.idx < privRep κ)) = true
        · simp only [hRng, ↓reduceIte]
          congr 1
          · by_cases hd : dir ∈ C <;> simp [hd, hA]
          · by_cases hrc : (1 - dir) ∈ C
            · simp [hrc]
            · simp only [hrc, ↓reduceIte]
              by_cases hHit : dir = sender ∧ sid.otId = otId ∧
                  rotIdx κ sid.block sid.idx sid.side = idx
              · rcases hHit with ⟨rfl, hOt, hRot⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng
                have hSidEq : sid = ⟨otId, (decodeRot κ idx).block, (decodeRot κ idx).idx,
                    (decodeRot κ idx).side⟩ := by
                  have hD := decodeRot_rotIdx (j := sid.block) hRng.2 sid.side
                  rw [hRot] at hD
                  cases sid
                  simp_all
                subst hSidEq
                rw [hF, Option.getD_some] at hRCNone
                simp [hRCNone]
              · simp only [hBNe dir sid.otId _ fun h1 h2 h3 => hHit ⟨h1, h2, h3⟩]
        · simp only [hRng, Bool.false_eq_true, ↓reduceIte])

/-- Shared scratch-occupancy lookup for honest receiver `bSlot` (`isY = false`) and `ySlot`
(`isY = true`) slots in `rotChoose`, `rotRecv`, and `auditStep`. -/
private theorem recv_rotSlot_occ {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId j k : ℕ} (side : Bool) (hot : otId < otCap κ) (hj : j < majWidth κ) (hk : k < privRep κ)
    (isY occ : Bool) (hNeAb : sim.simRecv sender otId ≠ .aborted)
    (hOcc : decide (rotIdx κ j k side < (if isY then recvYLim κ else recvBLim κ)
        (sim.simRecv sender otId)) = occ) :
    let slot := if isY then ySlot (cap κ) κ otId j k side else bSlot (cap κ) κ otId j k side
    slot < comOTExtCap cap otCap κ ∧ ¬(slot < cap κ) ∧
      ((sim.simHCom.hcom.bank (1 - sender)).bits slot).isSome = occ := by
  have hrLt : rotIdx κ j k side < numRots κ := rotIdx_lt hj hk side
  have hNumR : 2 * rotIdx κ j k side + 1 < 4 * numPairs κ := by
    unfold numRots at hrLt
    omega
  have hStr : 5 * numPairs κ + 2 * rotIdx κ j k side + 1 < comOTStride κ := by
    unfold comOTStride
    omega
  let off := 5 * numPairs κ + 2 * rotIdx κ j k side + if isY then 1 else 0
  have hOffLt : off < comOTStride κ := by
    dsimp only [off]
    split_ifs <;> omega
  have hSlotEq : (if isY then ySlot (cap κ) κ otId j k side else bSlot (cap κ) κ otId j k side) =
      otBase (cap κ) κ otId + off := by
    cases isY <;> simp only [off, ySlot, bSlot, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hlt : (if isY then ySlot (cap κ) κ otId j k side else bSlot (cap κ) κ otId j k side) <
      comOTExtCap cap otCap κ := by
    cases isY
    · exact bSlot_lt (c := cap κ) (oc := otCap κ) (side := side) hot hj hk
    · exact ySlot_lt (c := cap κ) (oc := otCap κ) (side := side) hot hj hk
  have hGe : cap κ ≤
      if isY then ySlot (cap κ) κ otId j k side else bSlot (cap κ) κ otId j k side := by
    rw [hSlotEq]
    unfold otBase
    omega
  refine ⟨hlt, by omega, (hInv.bankRel (1 - sender)).honestScratchBits hr _ hGe hlt occ ?_⟩
  rw [hSlotEq, slotOTId_eq_of_offset hOffLt, slotOff_eq_of_offset hOffLt, fin2_sub_self]
  have hOff1 : ¬(off < 4 * numPairs κ) := by dsimp only [off]; omega
  have hOff2 : ¬(off < 5 * numPairs κ) := by dsimp only [off]; omega
  have hOff3 : off < 9 * numPairs κ := by dsimp only [off]; split_ifs <;> omega
  have hDiv : (off - 5 * numPairs κ) / 2 = rotIdx κ j k side := by
    dsimp only [off]
    split_ifs <;> omega
  have hMod : ((off - 5 * numPairs κ) % 2 = 0) ↔ isY = false := by
    dsimp only [off]
    cases isY
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, iff_true]
      omega
    · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
      omega
  simp only [scratchOcc, hOff1, hOff2, hOff3, ↓reduceIte, hDiv, hMod]
  cases hPh : sim.simRecv sender otId with
  | aborted => exact absurd hPh hNeAb
  | _ =>
    cases isY <;> simp only [hPh, ↓reduceIte, Bool.false_eq_true] at hOcc ⊢ <;>
      exact congrArg some hOcc

private theorem recv_bSlot_occ {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId j k : ℕ} (side : Bool) (hot : otId < otCap κ) (hj : j < majWidth κ) (hk : k < privRep κ)
    (occ : Bool) (hNeAb : sim.simRecv sender otId ≠ .aborted)
    (hOcc : decide (rotIdx κ j k side < recvBLim κ (sim.simRecv sender otId)) = occ) :
    bSlot (cap κ) κ otId j k side < comOTExtCap cap otCap κ ∧
      ¬(bSlot (cap κ) κ otId j k side < cap κ) ∧
      ((sim.simHCom.hcom.bank (1 - sender)).bits (bSlot (cap κ) κ otId j k side)).isSome = occ :=
  recv_rotSlot_occ hInv hr side hot hj hk false occ hNeAb hOcc

private theorem recv_ySlot_occ {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId j k : ℕ} (side : Bool) (hot : otId < otCap κ) (hj : j < majWidth κ) (hk : k < privRep κ)
    (occ : Bool) (hNeAb : sim.simRecv sender otId ≠ .aborted)
    (hOcc : decide (rotIdx κ j k side < recvYLim κ (sim.simRecv sender otId)) = occ) :
    ySlot (cap κ) κ otId j k side < comOTExtCap cap otCap κ ∧
      ¬(ySlot (cap κ) κ otId j k side < cap κ) ∧
      ((sim.simHCom.hcom.bank (1 - sender)).bits (ySlot (cap κ) κ otId j k side)).isSome = occ :=
  recv_rotSlot_occ hInv hr side hot hj hk true occ hNeAb hOcc

private theorem recv_rotSlot_free {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId idx : ℕ} (isY : Bool) (hot : otId < otCap κ) (hidx : idx < numRots κ)
    (hNeAb : sim.simRecv sender otId ≠ .aborted)
    (hLim : (if isY then recvYLim κ else recvBLim κ) (sim.simRecv sender otId) = idx) :
    let rc := decodeRot κ idx
    let slot := if isY then ySlot (cap κ) κ otId rc.block rc.idx rc.side
      else bSlot (cap κ) κ otId rc.block rc.idx rc.side
    slot < comOTExtCap cap otCap κ ∧ ¬(slot < cap κ) ∧
      (sim.simHCom.hcom.bank (1 - sender)).bits slot = none := by
  have hdec := decodeRot_lt hidx
  have hRotEq : rotIdx κ (decodeRot κ idx).block (decodeRot κ idx).idx (decodeRot κ idx).side =
      idx := rotIdx_decodeRot κ idx
  obtain ⟨hLt, hGe, hOcc⟩ := recv_rotSlot_occ hInv hr (decodeRot κ idx).side hot hdec.1 hdec.2 isY
    false hNeAb (by simp only [hLim, hRotEq, lt_self_iff_false, decide_false])
  exact ⟨hLt, hGe, Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hOcc)⟩

private theorem recv_bSlot_free {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId idx : ℕ} {d : SimRecvData} (hot : otId < otCap κ) (hidx : idx < numRots κ)
    (hph : sim.simRecv sender otId = .rotChoose d idx) :
    let rc := decodeRot κ idx
    bSlot (cap κ) κ otId rc.block rc.idx rc.side < comOTExtCap cap otCap κ ∧
      ¬(bSlot (cap κ) κ otId rc.block rc.idx rc.side < cap κ) ∧
      (sim.simHCom.hcom.bank (1 - sender)).bits (bSlot (cap κ) κ otId rc.block rc.idx rc.side) =
        none :=
  recv_rotSlot_free hInv hr false hot hidx (by simp [hph]) (by simp [hph, recvBLim])

private theorem recv_ySlot_free {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId idx : ℕ} {d : SimRecvData} (hot : otId < otCap κ) (hidx : idx < numRots κ)
    (hph : sim.simRecv sender otId = .rotRecv d idx) :
    let rc := decodeRot κ idx
    ySlot (cap κ) κ otId rc.block rc.idx rc.side < comOTExtCap cap otCap κ ∧
      ¬(ySlot (cap κ) κ otId rc.block rc.idx rc.side < cap κ) ∧
      (sim.simHCom.hcom.bank (1 - sender)).bits (ySlot (cap κ) κ otId rc.block rc.idx rc.side) =
        none :=
  recv_rotSlot_free hInv hr true hot hidx (by simp [hph]) (by simp [hph, recvYLim])

private theorem recv_realBank_rotSlot_none {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {slot : ℕ} (hGe : ¬(slot < cap κ)) (hNone : (sim.simHCom.hcom.bank (1 - sender)).bits slot =
      none)
    (τ : FullTape (otCap κ) κ) :
    (realBank C (cap κ) (otCap κ) κ sim ideal track τ (1 - sender)).cap =
      cap κ + otCap κ * comOTStride κ ∧
    (realBank C (cap κ) (otCap κ) κ sim ideal track τ (1 - sender)).bits slot = none :=
  ⟨by simp [realBank, hr, (hInv.bankRel (1 - sender)).simCap],
   by simp [realBank, hr, hGe, hNone]⟩

private theorem midKernel_recvStep_rotChoose {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .rotChoose d idx) :
    let rc := decodeRot κ idx
    let sid : ComOTSid := ⟨otId, rc.block, rc.idx, rc.side⟩
    let s1 := sim.commitSlot (1 - sender) (bSlot (cap κ) κ otId rc.block rc.idx rc.side) false
    let st0 := (s1.simFOT sender sid).getD {}
    let st1 := if st0.receiverChoice.isNone then { st0 with receiverChoice := some false } else st0
    let s2 := s1.setFOT sender sid st1
    let next := if idx + 1 < numRots κ then SimRecvPhase.rotChoose d (idx + 1) else .rotRecv d 0
    let sim' := s2.setRecv sender otId next
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
      ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track τ)) := by
  intro rc sid s1 st0 st1 s2 next sim'
  let r := 1 - sender
  have hR0 := hInv.recvSlot sender hr otId hot
  have hidx : idx < numRots κ := by simpa [hph] using hR0.idxBounds
  have hdec := decodeRot_lt hidx
  have hRotEq : rotIdx κ rc.block rc.idx rc.side = idx := rotIdx_decodeRot κ idx
  have hCS0 : (track sender otId).rCoinSent = 0 := by simpa [hph] using hR0.rCoinSentEq
  have hAud0 : sender ∉ C → (track sender otId).rAudited = 0 := fun hNC => by
    simpa [hph] using hR0.rAuditedEq hNC
  have hDel0 : (track sender otId).rOpenedDelta = 0 := by simpa [hph] using hR0.rOpenedDeltaEq
  obtain ⟨hBLt, hBGe, hBNone⟩ := recv_bSlot_free hInv hr hot hidx hph
  have hRCNone : st0.receiverChoice = none := by
    have h1 := (hInv.fotRel.honestRecvInRange sender hr sid hot hdec.1 hdec.2 (by simp [sid,
      hph])).1
    rw [hph, hRotEq] at h1
    simp only [recvBLim, lt_self_iff_false, decide_false] at h1
    cases h : st0.receiverChoice with
    | none => rfl
    | some _ =>
      dsimp only [st0, s1, ComOTSimState.commitSlot, ComOTSimState.setBank] at h
      simp [h] at h1
  let L := lensB (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨idx, hidx⟩
  have hPt : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      unifBool.eval.map fun b =>
        ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track (L.set τ b))) := by
    intro τ real
    have hPh : real.hyb.recvPhase sender otId =
        .rotChoose (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d idx 0 false 0) idx := by
      simp [real, realOf, realRecvPhase, hr, hph]
    simp only [handleRecvStep, hPh, show idx / 2 / privRep κ = rc.block from rfl,
      show idx / 2 % privRep κ = rc.idx from rfl, show decide (idx % 2 = 1) = rc.side from rfl]
    rw [ProbOracleComp.runWith_sample_bind]
    simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, realSubOracle_qOT hr,
      PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    erw [PMF.bind_pure_comp]
    refine congrArg (PMF.map · _) (funext fun b => ?_)
    simp only [Prod.mk.injEq, true_and]
    congr 1
    let τ' := L.set τ b
    have hIndep : realOf C (cap κ) (otCap κ) κ sim ideal track τ' = real :=
      realOf_lensB_indep_rotChoose hInv hr hot hph hidx b τ
    have hEffB : effB C κ sender otId ideal (track sender otId) (getSlotTape τ' sender otId) idx =
        b := by
      unfold effB
      dsimp only
      have hAF : (if sender ∈ C then decide (pairIdx κ (decodeRot κ idx).block (decodeRot κ idx).idx
          < (track sender otId).rCoinSent)
        else decide (pairIdx κ (decodeRot κ idx).block (decodeRot κ idx).idx <
          (track sender otId).rAudited)) = false := by
        by_cases hS : sender ∈ C <;> simp [hS, hCS0, hAud0]
      simp [hAF, hDel0, hidx, τ', L, lensB, getSlotTape, hot, updateSlotTape_self]
    obtain ⟨hCap', hRB'⟩ := recv_realBank_rotSlot_none hInv hr hBGe hBNone τ'
    have hRC0 : ((sim.simFOT sender sid).getD {}).receiverChoice = none := hRCNone
    obtain ⟨hA_sim', hY_sim', hZ_sim'⟩ := recv_commit_scratch_eff_eq (C := C) (c := cap κ)
      (sim := sim) (sim' := sim') (ideal := ideal) (track := track) τ' rfl
      (fun s' ot' => by
        by_cases h1 : 1 - s' = r
        · rw [h1]
          simp only [sim', s2, s1, r, ComOTSimState.setRecv, ComOTSimState.setFOT,
            ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self]
          exact Function.update_of_ne (uSlot_ne_bSlot (by rw [hRotEq]; exact hidx)) _ _
        · simp [sim', s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
            ComOTSimState.commitSlot, ComOTSimState.setBank,
            Function.update_of_ne (show 1 - s' ≠ 1 - sender from h1)])
      (fun s' sid' => by
        by_cases hEq : s' = sender ∧ sid' = sid
        · rcases hEq with ⟨rfl, rfl⟩
          simp [sim', s2, st1, st0, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
            ComOTSimState.commitSlot, ComOTSimState.setBank, hRC0]
        · dsimp only [sim', s2, ComOTSimState.setRecv, ComOTSimState.setFOT]
          rw [update₂_of_ne _ sender s' sid sid' _ (not_and_or.mp hEq)]
          rfl)
    have hPhSelf : (let rd' := { realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d idx 0 false 0 with
          bBits := Function.update (realRecvData C (cap κ) κ sender otId sim ideal
            (track sender otId) (getSlotTape τ sender otId) d idx 0 false 0).bBits idx b }
        if idx + 1 < numRots κ then RecvOTPhase.rotChoose rd' (idx + 1) else .rotRecv rd' 0) =
        realRecvPhase C (cap κ) κ sender otId sim' ideal (track sender otId)
          (getSlotTape τ' sender otId) := by
      have hT : realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ' sender otId) d idx 0 false 0 =
          realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) d idx 0 false 0 := by
        have hP := congrFun (congrFun (congrArg (fun x => x.hyb.recvPhase) hIndep) sender) otId
        simpa [real, realOf, realRecvPhase, hr, hph] using hP
      have hDataEq : realRecvData C (cap κ) κ sender otId sim' ideal (track sender otId)
          (getSlotTape τ' sender otId) d (idx + 1) 0 false 0 =
          { realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
              (getSlotTape τ sender otId) d idx 0 false 0 with
            bBits := Function.update (realRecvData C (cap κ) κ sender otId sim ideal
              (track sender otId) (getSlotTape τ sender otId) d idx 0 false 0).bBits idx b } := by
        rw [← hT]
        unfold realRecvData
        dsimp only
        congr 1
        funext r'
        by_cases hrr : r' = idx
        · subst hrr
          simp [hEffB]
        · rw [Function.update_of_ne hrr]
          by_cases hlt : r' < idx
          · simp [hlt, show r' < idx + 1 by omega]
          · simp [hlt, show ¬(r' < idx + 1) by omega]
      simp only [realRecvPhase, hr, ↓reduceIte,
        show sim'.simRecv sender otId = next by simp [sim', ComOTSimState.setRecv]]
      by_cases hNext : idx + 1 < numRots κ
      · simp only [hNext, show next = .rotChoose d (idx + 1) by simp [next, hNext],
          ↓reduceIte, hDataEq]
      · have hEqN : idx + 1 = numRots κ := by omega
        simp only [hNext, show next = .rotRecv d 0 by simp [next, hNext], ↓reduceIte]
        rw [hEqN] at hDataEq
        simp only [hDataEq]
    have hSlotBit : b = effScratchBit C (cap κ) (otCap κ) κ sim' ideal track τ' r
        (bSlot (cap κ) κ otId rc.block rc.idx rc.side) := by
      have hSc := effScratchBit_bSlot (otId := otId) C (cap κ) (otCap κ) κ sim' ideal track τ'
        sender hdec.1 hdec.2 rc.side
      rw [hRotEq, hEffB] at hSc
      exact hSc.symm
    obtain ⟨hHybEq, hHComEq⟩ := realOf_recv_commit_scratch (sim := sim) (sim' := sim') hr hBGe b
      _ τ' (by rw [hCap']; exact hBLt) hRB' rfl rfl rfl
      (fun s' ot' hne => setRecv_ne s2 sender s' otId ot' next hne)
      (by simp [sim', s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
            ComOTSimState.commitSlot, ComOTSimState.setBank, rc])
      (fun p hp => by simp [sim', s2, s1, ComOTSimState.setRecv, ComOTSimState.setFOT,
        ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hp])
      hA_sim' hY_sim' hZ_sim' hPhSelf hSlotBit
    rw [show L.set τ b = τ' from rfl, ← hIndep]
    dsimp -zeta only [dirFotStepInput]
    simp only [show 1 - sender ≠ sender by omega, ↓reduceIte]
    rw [RealFlatState.mk.injEq]
    refine ⟨hHybEq, hHComEq, ?_⟩
    dsimp only [realOf]
    funext dir sid'
    by_cases hEq : dir = sender ∧ sid' = sid
    · rcases hEq with ⟨hEqD, hEqS⟩
      rw [hEqD, hEqS]
      have hdecB : rc.block < majWidth κ := hdec.1
      have hdecI : rc.idx < privRep κ := hdec.2
      simp only [Function.update_self, realFotEntry,
        show sim'.simFOT sender sid = some st1 by
          simp [sim', s2, ComOTSimState.setRecv, ComOTSimState.setFOT],
        Option.map_some, Option.some.injEq, sid, hot, hdecB, hdecI, decide_true, Bool.and_self,
        ↓reduceIte, st1, st0, s1, ComOTSimState.commitSlot, ComOTSimState.setBank, hRC0,
        Option.isNone_none, hr, hRotEq, hEffB]
      cases hOld : sim.simFOT sender sid with
      | none => simp [Option.map_none, Option.getD_none]
      | some old =>
        have hOldRC : old.receiverChoice = none := by simpa [hOld] using hRC0
        simp only [Option.map_some, Option.getD_some, hOldRC, Option.map_none,
          Option.isNone_none, ↓reduceIte, OTState.mk.injEq, and_true]
        by_cases hd : sender ∈ C <;> simp [hd, hA_sim']
    · have hne : dir ≠ sender ∨ sid' ≠ sid := not_and_or.mp hEq
      rw [update₂_of_ne _ sender dir sid sid' _ hne]
      unfold realFotEntry
      have hFNe : sim'.simFOT dir sid' = sim.simFOT dir sid' := by
        dsimp only [sim', s2, ComOTSimState.setRecv, ComOTSimState.setFOT]
        rw [update₂_of_ne _ sender dir sid sid' _ hne]
        rfl
      rw [hFNe]
      simp only [hA_sim']
  simp_rw [hPt]
  exact L.uniform_bind_eager fun τ =>
    ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal track τ))

/-! ### Phase 2 & 3: Deterministic `rotRecv` and `waitCoinS` -/

private theorem midKernel_recvStep_rotRecv {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .rotRecv d idx) :
    let rc := decodeRot κ idx
    let sa0 := a0Slot (cap κ) κ otId rc.block rc.idx rc.side
    let sa1 := a1Slot (cap κ) κ otId rc.block rc.idx rc.side
    let sid : ComOTSid := ⟨otId, rc.block, rc.idx, rc.side⟩
    let sBank := sim.simHCom.hcom.bank sender
    let st := (sim.simFOT sender sid).getD {}
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if (!sBank.comDelivered sa0 && sBank.aborted) || (!sBank.comDelivered sa1 && sBank.aborted) ||
          st.aborted then do
        let _ ← queryNet (.inr (.abortOT sender otId (1 - sender)))
        return (.ack, sim.setRecv sender otId .aborted)
      else if sBank.comDelivered sa0 && sBank.comDelivered sa1 &&
          st.delivered && st.senderMsgs.isSome && st.receiverChoice.isSome then
        let s1 := sim.commitSlot (1 - sender) (ySlot (cap κ) κ otId rc.block rc.idx rc.side) false
        let next := if idx + 1 < numRots κ then .rotRecv d (idx + 1) else .waitCoinS d 0
        return (.ack, s1.setRecv sender otId next)
      else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.recvStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro rc sa0 sa1 sid sBank st simComp
  let r := 1 - sender
  have hR0 := hInv.recvSlot sender hr otId hot
  have hidx : idx < numRots κ := by simpa [hph] using hR0.idxBounds
  have hdec := decodeRot_lt hidx
  have hRotEq : rotIdx κ rc.block rc.idx rc.side = idx := rotIdx_decodeRot κ idx
  obtain ⟨hYLt, hYGe, hYNone⟩ := recv_ySlot_free hInv hr hot hidx hph
  have hTr : ∀ s', updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId)))
      sim s' track = track := fun _ => by
    simp [updateTrack, updateTrackRecvStep, hph, MidTrack.set_self_eq]
  have hPh : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvPhase sender otId =
      .rotRecv (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) idx false 0) idx := fun _ => by
    simp [realOf, realRecvPhase, hr, hph]
  have hQ0 := recv_queryCommit_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ) (sim := sim)
    (ideal := ideal) (track := track) (sender := sender) sa0
  have hQ1 := recv_queryCommit_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ) (sim := sim)
    (ideal := ideal) (track := track) (sender := sender) sa1
  dsimp only [sa0] at hQ0
  dsimp only [sa1] at hQ1
  have hdecB : rc.block < majWidth κ := hdec.1
  have hdecI : rc.idx < privRep κ := hdec.2
  have hRO : ∀ τ,
      ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot sender
          ⟨otId, rc.block, rc.idx, rc.side⟩ |>.getD {}).receiverOutput =
        if st.aborted then some .aborted
        else if st.delivered && st.senderMsgs.isSome && st.receiverChoice.isSome then
          some (.delivered (effY C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) idx))
        else none := fun τ => by
    dsimp only [realOf, realFotEntry, st]
    have hCases : sim.simFOT sender sid = none ∨ ∃ s0, sim.simFOT sender sid = some s0 := by
      cases sim.simFOT sender sid <;> simp
    rcases hCases with hF | ⟨s0, hF⟩
    · simp only [show (⟨otId, rc.block, rc.idx, rc.side⟩ : ComOTSid) = sid from rfl, hF]
      rfl
    · simp only [show (⟨otId, rc.block, rc.idx, rc.side⟩ : ComOTSid) = sid from rfl, hF,
        Option.map_some, Option.getD_some, sid, hot, hdecB, hdecI, decide_true, Bool.and_self,
        ↓reduceIte, hr, hRotEq, OTState.receiverOutput]
      by_cases hsC : sender ∈ C
      · cases s0.aborted <;> cases s0.delivered <;> cases hSM : s0.senderMsgs <;>
          cases s0.receiverChoice <;> simp [hsC, Option.map_none, Option.map_some]
        dsimp only [sid, rc, decodeRot] at hF
        simp [effY, hsC, hF, hSM]
      · cases s0.aborted <;> cases s0.delivered <;> cases s0.senderMsgs <;>
          cases s0.receiverChoice <;> simp [hsC, Option.map_none, Option.map_some]
        simp only [effY, hsC, ↓reduceIte, OTMessages.select]
        cases effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId) idx <;> rfl
  have hFotKeep : ∀ τ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      Function.update real.fot sender
        (Function.update (real.fot sender) ⟨otId, rc.block, rc.idx, rc.side⟩
          (some ((real.fot sender ⟨otId, rc.block, rc.idx, rc.side⟩).getD {}))) = real.fot := by
    have hRC1 := (hInv.fotRel.honestRecvInRange sender hr sid hot hdec.1 hdec.2
      (by simp [sid, hph])).1
    simp only [sid, hph, hRotEq, recvBLim, hidx, decide_true] at hRC1
    cases hF : sim.simFOT sender sid with
    | none => simp [sid, hF] at hRC1
    | some _ =>
      intro τ real
      funext d' sid'
      by_cases hEq : d' = sender ∧ sid' = sid
      · rcases hEq with ⟨rfl, rfl⟩
        simp [real, realOf, realFotEntry, sid, hF]
      · exact update₂_of_ne _ sender d' sid sid' _ (not_and_or.mp hEq)
  by_cases hAb : ((!sBank.comDelivered sa0 && sBank.aborted) ||
      (!sBank.comDelivered sa1 && sBank.aborted) || st.aborted) = true
  · refine recvStep_pure_pointwise (sim' := sim.setRecv sender otId .aborted) (rOut := .ack)
      (by
        simp only [simComp, hAb, ↓reduceIte]
        exact runWith_recv_abort sender otId)
      (hTr _) fun τ => by
      simp only [handleRecvStep, hPh τ, show idx / 2 / privRep κ = rc.block from rfl,
        show idx / 2 % privRep κ = rc.idx from rfl, show decide (idx % 2 = 1) = rc.side from rfl,
        ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, hQ0 τ, hQ1 τ, realSubOracle_qOT hr,
        dirFotStepInput, show 1 - sender ≠ sender by omega, ↓reduceIte, PMF.pure_bind, hFotKeep τ,
        hRO τ]
      cases h1 : (sim.simHCom.hcom.bank sender).comDelivered
          (a0Slot (cap κ) κ otId rc.block rc.idx rc.side) <;>
        cases h2 : (sim.simHCom.hcom.bank sender).comDelivered
          (a1Slot (cap κ) κ otId rc.block rc.idx rc.side) <;>
        cases h3 : (sim.simHCom.hcom.bank sender).aborted <;> cases h4 : st.aborted <;>
        cases h5 : (st.delivered && st.senderMsgs.isSome && st.receiverChoice.isSome) <;>
        simp_all [sBank, sa0, sa1, ProbOracleComp.runWith_pure, realOf_recv_abort hr otId τ]
  · have hAbF : ((!sBank.comDelivered sa0 && sBank.aborted) ||
        (!sBank.comDelivered sa1 && sBank.aborted) || st.aborted) = false :=
      Bool.eq_false_iff.mpr hAb
    have hStAbF : st.aborted = false := by cases h : st.aborted <;> simp_all
    by_cases hOk : (sBank.comDelivered sa0 && sBank.comDelivered sa1 &&
        st.delivered && st.senderMsgs.isSome && st.receiverChoice.isSome) = true
    · let s1 := sim.commitSlot r (ySlot (cap κ) κ otId rc.block rc.idx rc.side) false
      let next := if idx + 1 < numRots κ then SimRecvPhase.rotRecv d (idx + 1) else .waitCoinS d 0
      let sim' := s1.setRecv sender otId next
      refine recvStep_pure_pointwise (sim' := sim') (ideal' := ideal) (track' := track)
        (rOut := .ack)
        (by
          simp only [simComp, hAbF, Bool.false_eq_true, ↓reduceIte]
          simp only [hOk, ↓reduceIte, s1, next, sim', ProbOracleComp.runWith_pure]
          rfl)
        (hTr _) fun τ => ?_
      simp only [Bool.and_eq_true] at hOk
      obtain ⟨hCapR, hRYNone⟩ := recv_realBank_rotSlot_none hInv hr hYGe hYNone τ
      simp only [handleRecvStep, hPh τ, show idx / 2 / privRep κ = rc.block from rfl,
        show idx / 2 % privRep κ = rc.idx from rfl, show decide (idx % 2 = 1) = rc.side from rfl,
        ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, hQ0 τ, hQ1 τ, realSubOracle_qOT hr,
        dirFotStepInput, show 1 - sender ≠ sender by omega, ↓reduceIte, PMF.pure_bind, hFotKeep τ,
        hRO τ, hStAbF, hOk.1.1.2, hOk.1.2, hOk.2, Bool.false_eq_true, Bool.and_self,
        show (sim.simHCom.hcom.bank sender).comDelivered
          (a0Slot (cap κ) κ otId rc.block rc.idx rc.side) = true from hOk.1.1.1.1,
        show (sim.simHCom.hcom.bank sender).comDelivered
          (a1Slot (cap κ) κ otId rc.block rc.idx rc.side) = true from hOk.1.1.1.2]
      have hBeqF : ∀ (a b : ℕ) (y : Bool),
          (some (HComAndOutput.committed a) == some .aborted ||
           some (HComAndOutput.committed b) == some .aborted ||
           some (OTOutput.delivered y) == some .aborted) = false := fun _ _ _ => by simp
      simp only [hBeqF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        realSubOracle_qHCom hr, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
      obtain ⟨hA_sim', hY_sim', hZ_sim'⟩ := recv_commit_scratch_eff_eq (C := C) (c := cap κ)
        (sim := sim) (sim' := sim') (ideal := ideal) (track := track) τ rfl
        (fun s' ot' => by
          by_cases h1 : 1 - s' = r
          · rw [h1]
            simp only [sim', s1, r, ComOTSimState.setRecv, ComOTSimState.commitSlot,
              ComOTSimState.setBank, Function.update_self]
            exact Function.update_of_ne (uSlot_ne_ySlot (hRotEq.symm ▸ hidx)) _ _
          · simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank,
              Function.update_of_ne h1])
        (fun _ _ => rfl)
      let yVal := effY C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) idx
      let rd := realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) idx false 0
      have hDataEq : realRecvData C (cap κ) κ sender otId sim' ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (idx + 1) false 0 =
          { rd with yBits := Function.update rd.yBits idx yVal } := by
        unfold rd realRecvData
        dsimp only
        congr 1
        funext r'
        by_cases hrr : r' = idx
        · subst hrr
          simp [yVal, hY_sim']
        · rw [Function.update_of_ne hrr]
          by_cases hlt : r' < idx <;> simp [hlt, show (r' < idx + 1) ↔ r' < idx by omega, hY_sim']
      obtain ⟨hHybEq, hHComEq⟩ := realOf_recv_commit_scratch (sim := sim) (sim' := sim') hr hYGe
        yVal
        (let rd' := { rd with yBits := Function.update rd.yBits idx yVal }
          if idx + 1 < numRots κ then RecvOTPhase.rotRecv rd' (idx + 1) else .waitCoinS rd' 0)
        τ (hCapR.symm ▸ hYLt) hRYNone rfl rfl rfl
        (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
        (by simp [sim', s1, r, ComOTSimState.setRecv, ComOTSimState.commitSlot,
              ComOTSimState.setBank, rc])
        (fun p hp => by simp [sim', s1, r, ComOTSimState.setRecv, ComOTSimState.commitSlot,
          ComOTSimState.setBank, hp])
        hA_sim' hY_sim' hZ_sim'
        (by
          simp only [realRecvPhase, hr, ↓reduceIte,
            show sim'.simRecv sender otId = next by simp [sim', ComOTSimState.setRecv], next]
          by_cases hNext : idx + 1 < numRots κ
          · simp only [hNext, ↓reduceIte, hDataEq]
          · have hEqN : idx + 1 = numRots κ := by omega
            simp only [hNext, ↓reduceIte]
            rw [hEqN] at hDataEq
            simp only [hDataEq])
        (by
          have hSc := effScratchBit_ySlot (otId := otId) C (cap κ) (otCap κ) κ sim' ideal track τ
            sender hdec.1 hdec.2 rc.side
          rw [hRotEq, hY_sim'] at hSc
          exact hSc.symm)
      refine congrArg (PMF.pure ∘ fun s => (_, packReal cap otCap κ C s)) ?_
      rw [RealFlatState.mk.injEq]
      refine ⟨hHybEq, hHComEq, ?_⟩
      funext dir sid'
      dsimp only [realOf]
      unfold realFotEntry
      simp only [show sim'.simFOT = sim.simFOT from rfl, hA_sim']
    · have hOkF : (sBank.comDelivered sa0 && sBank.comDelivered sa1 &&
          st.delivered && st.senderMsgs.isSome && st.receiverChoice.isSome) = false :=
        Bool.eq_false_iff.mpr hOk
      refine recvStep_pure_pointwise (sim' := sim) (ideal' := ideal) (rOut := .ack)
        (by
          simp only [simComp, hAbF, Bool.false_eq_true, ↓reduceIte]
          simp only [hOkF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure])
        (hTr _) fun τ => ?_
      simp only [handleRecvStep, hPh τ, show idx / 2 / privRep κ = rc.block from rfl,
        show idx / 2 % privRep κ = rc.idx from rfl, show decide (idx % 2 = 1) = rc.side from rfl,
        ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, hQ0 τ, hQ1 τ, realSubOracle_qOT hr,
        dirFotStepInput, show 1 - sender ≠ sender by omega, ↓reduceIte, PMF.pure_bind, hFotKeep τ,
        hRO τ]
      cases h1 : (sim.simHCom.hcom.bank sender).comDelivered
          (a0Slot (cap κ) κ otId rc.block rc.idx rc.side) <;>
        cases h2 : (sim.simHCom.hcom.bank sender).comDelivered
          (a1Slot (cap κ) κ otId rc.block rc.idx rc.side) <;>
        cases h3 : (sim.simHCom.hcom.bank sender).aborted <;>
        cases h4 : (st.delivered && st.senderMsgs.isSome && st.receiverChoice.isSome) <;>
        simp_all [sBank, sa0, sa1, ProbOracleComp.runWith_pure]

private theorem midKernel_recvStep_waitCoinS {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (_hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (_hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .waitCoinS d idx) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let scs := cSSlot (cap κ) κ otId j k
    let sBank := sim.simHCom.hcom.bank sender
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if !sBank.comDelivered scs && sBank.aborted then do
        let _ ← queryNet (.inr (.abortOT sender otId (1 - sender)))
        return (.ack, sim.setRecv sender otId .aborted)
      else if sBank.comDelivered scs then
        let next := if idx + 1 < numPairs κ then .waitCoinS d (idx + 1) else .coinSend d 0
        return (.ack, sim.setRecv sender otId next)
      else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.recvStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro j k scs sBank simComp
  have hTr : ∀ s', updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.recvStep sender otId))) sim s' track = track := fun s' => by
    simp [updateTrack, updateTrackRecvStep, hph, MidTrack.set_self_eq]
  have hPh : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvPhase sender otId =
      .waitCoinS (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0) idx := fun τ => by
    simp [realOf, realRecvPhase, hr, hph]
  have hQ1 := fun τ => recv_queryCommit_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
    (sim := sim) (ideal := ideal) (track := track) (sender := sender)
    (cSSlot (cap κ) κ otId j k) τ
  have hD_j : idx / privRep κ = j := rfl
  have hD_k : idx % privRep κ = k := rfl
  by_cases hAb : (!sBank.comDelivered scs && sBank.aborted) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAb
    have hAb1 : (sim.simHCom.hcom.bank sender).comDelivered (cSSlot (cap κ) κ otId j k) = false :=
      hAb.1
    have hAb2 : (sim.simHCom.hcom.bank sender).aborted = true := hAb.2
    refine recvStep_pure_pointwise
      (by
        simp only [simComp, hAb.1, hAb.2, Bool.not_false, Bool.and_self, ↓reduceIte]
        exact runWith_recv_abort sender otId)
      (hTr _) fun τ => by
      simp [handleRecvStep, hPh τ, hD_j, hD_k, ProbOracleComp.runWith_bind,
        realSubOracle_qHCom hr, hQ1 τ, hAb1, hAb2, ProbOracleComp.runWith_pure,
        realOf_recv_abort hr otId τ]
  · have hAbF : (!sBank.comDelivered scs && sBank.aborted) = false := Bool.eq_false_iff.mpr hAb
    by_cases hDel : sBank.comDelivered scs = true
    · have hDel' : (sim.simHCom.hcom.bank sender).comDelivered (cSSlot (cap κ) κ otId j k) = true :=
        hDel
      let next := if idx + 1 < numPairs κ then SimRecvPhase.waitCoinS d (idx + 1) else .coinSend d 0
      refine recvStep_pure_pointwise
        (by
          simp only [simComp, hAbF, Bool.false_eq_true, ↓reduceIte]
          simp only [hDel, ↓reduceIte, ProbOracleComp.runWith_pure]
          rfl) (hTr _) fun τ => ?_
      simp only [handleRecvStep, hPh τ, hD_j, hD_k, ProbOracleComp.runWith_bind,
        realSubOracle_qHCom hr, hQ1 τ, hDel', ↓reduceIte, PMF.pure_bind,
        ProbOracleComp.runWith_pure, PMF.pure_map]
      have hPhEq := realOf_recv_phase_only (C := C) (cap := cap) (otCap := otCap) (κ := κ)
        (sim := sim) (ideal := ideal) (ideal' := ideal) (track := track) (track' := track)
        hr otId next rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => rfl)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ τ τ
        (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩)
      rw [hPhEq]
      congr 1
      congr 1
      congr 1
      congr 1
      simp only [realRecvPhase, hr, ↓reduceIte, ComOTSimState.setRecv, Function.update_self, next]
      by_cases hlt : idx + 1 < numPairs κ <;> simp only [hlt, ↓reduceIte] <;> rfl
    · have hDelF : sBank.comDelivered scs = false := Bool.eq_false_iff.mpr hDel
      have hDelF' : (sim.simHCom.hcom.bank sender).comDelivered (cSSlot (cap κ) κ otId j k) =
          false := hDelF
      have hAbS : (sim.simHCom.hcom.bank sender).aborted = false := by
        cases h : sBank.aborted <;> simp_all
      refine recvStep_pure_pointwise
        (by
          simp only [simComp, hAbF, Bool.false_eq_true, ↓reduceIte]
          simp only [hDelF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]
          rfl)
        (hTr _) fun τ => by
        simp [handleRecvStep, hPh τ, hD_j, hD_k, ProbOracleComp.runWith_bind,
          realSubOracle_qHCom hr, hQ1 τ, hDelF', hAbS, ProbOracleComp.runWith_pure]

/-- Pre-wire (`recvWireLim = 0`) scratch-bit equality across a receiver phase/opening step. -/
private theorem realBank_bits_eq_preWire {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal : ComOTState} {track track' : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} {otId : ℕ}
    (hNeAb : sim.simRecv sender otId ≠ .aborted)
    (hWire0 : recvWireLim κ (sim.simRecv sender otId) = 0)
    (τ₁ τ₂ : FullTape (otCap κ) κ)
    (hA : ∀ s' ot' r' b,
      effA C (cap κ) κ s' ot' sim' ideal (track' s' ot') (getSlotTape τ₁ s' ot') r' b =
        effA C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot') r' b)
    (hCS : ∀ s' ot' p,
      effCS κ (track' s' ot') (getSlotTape τ₁ s' ot') p =
        effCS κ (track s' ot') (getSlotTape τ₂ s' ot') p)
    (hEffB : ∀ s' ot' r',
      effB C κ s' ot' ideal (track' s' ot') (getSlotTape τ₁ s' ot') r' =
        effB C κ s' ot' ideal (track s' ot') (getSlotTape τ₂ s' ot') r')
    (hY : ∀ s' ot' r',
      effY C (cap κ) κ s' ot' sim' ideal (track' s' ot') (getSlotTape τ₁ s' ot') r' =
        effY C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot') r')
    (hEffU : ∀ s' ot',
      effU s' ot' ideal (track' s' ot') (getSlotTape τ₁ s' ot') =
        effU s' ot' ideal (track s' ot') (getSlotTape τ₂ s' ot'))
    (hZOther : ∀ s' ot', (s' ≠ sender ∨ ot' ≠ otId) →
      effZ C (cap κ) κ s' ot' sim' ideal (track' s' ot') (getSlotTape τ₁ s' ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot'))
    (p : Fin 2) (hpC : p ∉ C) (id : ℕ) :
    (if id < cap κ then (ideal.hcomAnd.hcom.bank p).bits id
     else if ((sim.simHCom.hcom.bank p).bits id).isSome then
       some (effScratchBit C (cap κ) (otCap κ) κ sim ideal track τ₂ p id)
     else none) =
    (if id < cap κ then (ideal.hcomAnd.hcom.bank p).bits id
     else if ((sim.simHCom.hcom.bank p).bits id).isSome then
       some (effScratchBit C (cap κ) (otCap κ) κ sim' ideal track' τ₁ p id)
     else none) := by
  by_cases hid : id < cap κ
  · simp [hid]
  · simp only [hid, ↓reduceIte]
    cases hBit : (sim.simHCom.hcom.bank p).bits id
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
      have hlt := (hInv.bankRel p).simBitsLt id (by simp [hBit])
      have hGe : cap κ ≤ id := by omega
      have hNoWire : ∀ (h1 : ¬slotOff (cap κ) κ id < 4 * numPairs κ)
          (h2 : ¬slotOff (cap κ) κ id < 5 * numPairs κ)
          (h3 : ¬slotOff (cap κ) κ id < 9 * numPairs κ)
          (h5 : slotOff (cap κ) κ id ≠ 9 * numPairs κ),
          ¬((1 - p) = sender ∧ slotOTId (cap κ) κ id = otId) := fun h1 h2 h3 h5 ⟨hpEq, hotEq⟩ => by
        have hOcc := (hInv.bankRel p).honestScratchBits hpC id hGe hlt false (by
          unfold scratchOcc
          simp only [h1, h2, h3, h5, ↓reduceIte, hotEq, hpEq]
          cases hph : sim.simRecv sender otId with
          | aborted => exact absurd hph hNeAb
          | _ =>
            rw [hph] at hWire0
            simp [hWire0])
        rw [hBit] at hOcc
        cases hOcc
      unfold effScratchBit effScratchOff
      dsimp only
      split_ifs with h1 h2 h3 h4 h5 h6
      · exact (hA ..).symm
      · exact (hCS ..).symm
      · exact (hEffB ..).symm
      · exact (hY ..).symm
      · exact (hEffU ..).symm
      · exact (congrFun (hZOther _ _ (not_and_or.mp (hNoWire h1 h2 h3 h5))) _).symm
      · unfold effWire
        rw [hZOther _ _ (not_and_or.mp (hNoWire h1 h2 h3 h5))]

/-- Shared `effB` congruence across flipping `lensB` at `rotIdx κ j k cBit` when advancing the
active receiver audit counter (`rCoinSent` if `sender ∈ C`, `rAudited` if `sender ∉ C`) from
`idx` to `idx + 1` while `rOpenedDelta = 0`. -/
private theorem effB_lensB_flip_eq {C : Finset (Fin 2)} {oc κ : ℕ} {sender : Fin 2} {otId idx : ℕ}
    (hot : otId < oc) (hidx : idx < numPairs κ) {ideal : ComOTState}
    {tr tr' : SlotTrack} (cBit bAud : Bool) (τ : FullTape oc κ) (r' : ℕ)
    (hCnt0 : (if sender ∈ C then tr.rCoinSent else tr.rAudited) = idx)
    (hCnt1 : (if sender ∈ C then tr'.rCoinSent else tr'.rAudited) = idx + 1)
    (hDel0 : tr.rOpenedDelta = 0) (hDel1 : tr'.rOpenedDelta = 0)
    (hAudSide : tr'.rAudSide = Function.update tr.rAudSide idx cBit)
    (hAudB : tr'.rAudB = Function.update tr.rAudB idx bAud) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let rAud := rotIdx κ j k cBit
    let hrAudLt : rAud < numRots κ := rotIdx_lt (decodePair_lt hidx).1 (decodePair_lt hidx).2 cBit
    let L := lensB (oc := oc) (κ := κ) sender ⟨otId, hot⟩ ⟨rAud, hrAudLt⟩
    effB C κ sender otId ideal tr' (getSlotTape τ sender otId) r' =
      effB C κ sender otId ideal tr (getSlotTape (L.set τ bAud) sender otId) r' := by
  intro j k rAud hrAudLt L
  have hdec := decodePair_lt hidx
  have hPairEq : pairIdx κ j k = idx := pairIdx_decodePair κ idx
  have hUpdateNe : ∀ (hrl : r' < numRots κ), r' ≠ rAud →
      (getSlotTape τ sender otId).b ⟨r', hrl⟩ =
        (getSlotTape (L.set τ bAud) sender otId).b ⟨r', hrl⟩ := fun hrl hrNe => by
    simp only [L, lensB, getSlotTape, hot, ↓reduceDIte, updateSlotTape_self]
    have hfin : (⟨r', hrl⟩ : Fin (numRots κ)) ≠ ⟨rAud, hrAudLt⟩ :=
      fun h => hrNe (congrArg Fin.val h)
    exact (Function.update_of_ne hfin _ _).symm
  unfold effB
  cases hD' : decodeRot κ r' with
  | mk j' k' side' =>
    dsimp only
    by_cases hsC : sender ∈ C <;>
    · simp only [hsC, ↓reduceIte] at hCnt0 hCnt1 ⊢
      simp only [hCnt0, hCnt1, hAudSide, hAudB, hDel0, hDel1,
        Nat.not_lt_zero, decide_false, Bool.false_and, Bool.false_eq_true]
      set p' := pairIdx κ j' k'
      by_cases hlt : p' < idx
      · have hne : p' ≠ idx := by omega
        simp only [hlt, show p' < idx + 1 by omega, decide_true, Bool.true_and,
          Function.update_of_ne hne]
        by_cases hSide : side' = tr.rAudSide p'
        · simp [hSide]
        · simp only [hSide, beq_iff_eq, ↓reduceIte]
          split_ifs with hrl
          · exact hUpdateNe hrl fun h => by
              subst h
              have hDec : decodeRot κ rAud = ⟨j, k, cBit⟩ := decodeRot_rotIdx hdec.2 cBit
              rw [hD'] at hDec
              cases hDec
              have hP : p' = idx := hPairEq
              omega
          · rfl
      · by_cases heq : p' = idx
        · by_cases hSide : side' = cBit
          · have hrEq : r' = rAud := by
              have hk'lt : k' < privRep κ := by
                have hki := congrArg RotCoord.idx hD'
                dsimp only at hki
                rw [← hki]
                exact Nat.mod_lt _ (privRep_pos κ)
              have hEqPair : (j', k') = (j, k) :=
                (decodePair_pairIdx (j := j') hk'lt).symm.trans
                  (by rw [show pairIdx κ j' k' = idx from heq])
              have hj' : j' = j := congrArg Prod.fst hEqPair
              have hk' : k' = k := congrArg Prod.snd hEqPair
              rw [← rotIdx_decodeRot κ r', hD']
              dsimp only
              rw [hj', hk', hSide]
            subst hrEq
            simp [heq, hSide, hrAudLt, L, lensB, getSlotTape, hot, updateSlotTape_self]
          · have hrNe : r' ≠ rAud := fun h => by
              subst h
              dsimp only [rAud] at hD'
              rw [decodeRot_rotIdx hdec.2 cBit] at hD'
              cases hD'
              exact hSide rfl
            simp only [heq, lt_self_iff_false, Nat.lt_succ_self, decide_false, decide_true,
              Function.update_self, hSide, beq_iff_eq, Bool.false_and, Bool.true_and,
              Bool.false_eq_true, ↓reduceIte]
            split_ifs with hrl
            · exact hUpdateNe hrl hrNe
            · rfl
        · have hge : ¬(p' < idx + 1) := by omega
          have hrNe : r' ≠ rAud := fun h => by
            subst h
            have hDec : decodeRot κ rAud = ⟨j, k, cBit⟩ := decodeRot_rotIdx hdec.2 cBit
            rw [hD'] at hDec
            cases hDec
            exact heq hPairEq
          simp only [hlt, hge, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          split_ifs with hrl
          · exact hUpdateNe hrl hrNe
          · rfl

private theorem openedLin_beq_aborted_false (o : Option Bool) (l : List ℕ) :
    (o.map (HComAndOutput.openedLin l) == some .aborted) = false := by cases o <;> rfl

private theorem recv_queryOpen_nonUser {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} {l : List ℕ} (hNU : l.all (· < cap κ) = false) (τ : FullTape (otCap κ) κ) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let sBank := sim.simHCom.hcom.bank sender
    real.hcom.stepInput (1 - sender) (.queryOpen l) =
      (if sBank.openDelivered l then (sBank.opened l).map (HComAndOutput.openedLin l)
       else if sBank.aborted then some .aborted else none, real.hcom) := by
  have h := realBank_sender_queryOpen_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
    (sim := sim) (ideal := ideal) (track := track) (sender := 1 - sender) hNU τ
  rwa [fin2_sub_self] at h

private theorem auditStep_open_bank_eq {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} (hr : (1 - sender) ∉ C) (otId j k : ℕ) (cBit bAud yAud : Bool)
    (nextPh : SimRecvPhase) (τ : FullTape (otCap κ) κ) :
    let r := 1 - sender
    let sim' := ((sim.openSlot r [bSlot (cap κ) κ otId j k cBit] bAud).openSlot
      r [ySlot (cap κ) κ otId j k cBit] yAud).setRecv sender otId nextPh
    (fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
      else (sim'.simHCom.hcom.bank r).opened l) =
    Function.update (Function.update
      ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank r).opened
      [bSlot (cap κ) κ otId j k cBit] (some bAud))
      [ySlot (cap κ) κ otId j k cBit] (some yAud) := by
  intro r sim'
  have hBNU : [bSlot (cap κ) κ otId j k cBit].all (· < cap κ) = false := by
    simp [bSlot, otBase]
    omega
  have hYNU : [ySlot (cap κ) κ otId j k cBit].all (· < cap κ) = false := by
    simp [ySlot, otBase]
    omega
  funext l
  dsimp only [realOf]
  unfold realBank
  simp only [r, hr, ↓reduceIte]
  by_cases hl : l.all (· < cap κ) = true
  · simp only [hl, ↓reduceIte]
    rw [Function.update_of_ne (fun h => by rw [h, hYNU] at hl; cases hl),
      Function.update_of_ne (fun h => by rw [h, hBNU] at hl; cases hl)]
    simp [hl]
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, r, sim', ComOTSimState.setRecv,
      ComOTSimState.openSlot, ComOTSimState.setBank, Function.update_self]
    by_cases h1 : l = [ySlot (cap κ) κ otId j k cBit]
    · subst h1
      update_simp
    · by_cases h0 : l = [bSlot (cap κ) κ otId j k cBit]
      · subst h0
        update_simp
      · update_simp

private theorem auditStep_open_meta {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .auditStep d idx) {cSVal : Bool}
    (hDel1 : (sim.simHCom.hcom.bank sender).openDelivered
      [cSSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2] = true)
    (hDel2 : (sim.simHCom.hcom.bank sender).openDelivered
      [a0Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        true ∧
      (sim.simHCom.hcom.bank sender).openDelivered
      [a1Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        true) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let cBit := cSVal ^^ d.cRBits idx
    let sBank := sim.simHCom.hcom.bank sender
    idx < numPairs κ ∧ (j < majWidth κ ∧ k < privRep κ) ∧ pairIdx κ j k = idx ∧
    (track sender otId).rCoinSent = numPairs κ ∧ (track sender otId).rOpenedDelta = 0 ∧
    (!sBank.openDelivered [cSSlot (cap κ) κ otId j k] && sBank.aborted) = false ∧
    ((!sBank.openDelivered [a0Slot (cap κ) κ otId j k cBit] && sBank.aborted) ||
      (!sBank.openDelivered [a1Slot (cap κ) κ otId j k cBit] && sBank.aborted)) = false ∧
    rotIdx κ j k cBit < numRots κ := by
  have hR0 := hInv.recvSlot sender hr otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hR0.idxBounds
  have hdec := decodePair_lt hidx
  exact ⟨hidx, hdec, pairIdx_decodePair κ idx, by simpa [hph] using hR0.rCoinSentEq,
    by simpa [hph] using hR0.rOpenedDeltaEq, by simp [hDel1], by simp [hDel2.1, hDel2.2],
    rotIdx_lt hdec.1 hdec.2 _⟩

/-! ### Phase 4: `coinSend` (`cR` + lazy `bAud` when `sender ∈ C`) -/

/-- Shared pre-wire (`recvWireLim = 0`) receiver frame lemma (reused by `coinSend_leaf` and
`midKernel_recvStep_auditStep_open_honest`): updates only `sentCoinR`, `recvPhase sender otId`, and
`(bank (1 - sender)).opened` in `realOf`. -/
private theorem realOf_recv_preWire_frame {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal : ComOTState} {track track' : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hNeAb : sim.simRecv sender otId ≠ .aborted)
    (hWire0 : recvWireLim κ (sim.simRecv sender otId) = 0)
    (hFOT : sim'.simFOT = sim.simFOT) (hAB : sim'.simABits = sim.simABits)
    (hS : sim'.simSender = sim.simSender) (hAnd : sim'.simHCom.andSlots = sim.simHCom.andSlots)
    (hRNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → sim'.simRecv s ot = sim.simRecv s ot)
    (hBankNe : ∀ q ≠ 1 - sender, sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q)
    (hBankSelf : sim'.simHCom.hcom.bank (1 - sender) =
      { sim.simHCom.hcom.bank (1 - sender) with
        opened := (sim'.simHCom.hcom.bank (1 - sender)).opened })
    (hTrNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → track' s ot = track s ot)
    (hTrSend : (track' sender otId).sCS = (track sender otId).sCS ∧
      (track' sender otId).sCR = (track sender otId).sCR ∧
      (track' sender otId).sDelta = (track sender otId).sDelta ∧
      (track' sender otId).sAlign0 = (track sender otId).sAlign0 ∧
      (track' sender otId).sAlign1 = (track sender otId).sAlign1 ∧
      (track' sender otId).sDBit = (track sender otId).sDBit ∧
      (track' sender otId).sE0 = (track sender otId).sE0 ∧
      (track' sender otId).sE1 = (track sender otId).sE1 ∧
      (track' sender otId).sOpenedCoin = (track sender otId).sOpenedCoin ∧
      (track' sender otId).sOpenedAlign = (track sender otId).sOpenedAlign ∧
      (track' sender otId).sOpenedE = (track sender otId).sOpenedE ∧
      (track' sender otId).pivot = (track sender otId).pivot)
    (hTrU : (track' sender otId).rOpenedD = (track sender otId).rOpenedD ∧
      (track' sender otId).rDBit = (track sender otId).rDBit)
    (τ₁ τ₂ : FullTape (otCap κ) κ)
    (hEffB_self : ∀ r',
      effB C κ sender otId ideal (track' sender otId) (getSlotTape τ₁ sender otId) r' =
        effB C κ sender otId ideal (track sender otId) (getSlotTape τ₂ sender otId) r')
    (hTapeNe : ∀ s ot, s ≠ sender ∨ ot ≠ otId → getSlotTape τ₁ s ot = getSlotTape τ₂ s ot)
    (hOtherSelf : (getSlotTape τ₁ sender otId).a = (getSlotTape τ₂ sender otId).a ∧
      (getSlotTape τ₁ sender otId).cS = (getSlotTape τ₂ sender otId).cS ∧
      (getSlotTape τ₁ sender otId).u = (getSlotTape τ₂ sender otId).u) :
    let r := 1 - sender
    let real₂ := realOf C (cap κ) (otCap κ) κ sim ideal track τ₂
    let newPh := realRecvPhase C (cap κ) κ sender otId sim' ideal
      (track' sender otId) (getSlotTape τ₁ sender otId)
    let newBank := { real₂.hcom.hcom.bank r with
      opened := fun l => if l.all (· < cap κ) then (ideal.hcomAnd.hcom.bank r).opened l
        else (sim'.simHCom.hcom.bank r).opened l }
    realOf C (cap κ) (otCap κ) κ sim' ideal track' τ₁ =
      { real₂ with
        hyb := { real₂.hyb.setRecv sender otId newPh with sentCoinR := sim'.simSentCoinR }
        hcom := { real₂.hcom with
          hcom := { bank := Function.update real₂.hcom.hcom.bank r newBank } } } := by
  intro r real₂ newPh newBank
  have hBitsEq : ∀ q,
      (sim'.simHCom.hcom.bank q).bits = (sim.simHCom.hcom.bank q).bits := fun q => by
    by_cases hqr : q = r
    · subst hqr
      rw [hBankSelf]
    · rw [hBankNe q hqr]
  have hEffB : ∀ s' ot' r',
      effB C κ s' ot' ideal (track' s' ot') (getSlotTape τ₁ s' ot') r' =
        effB C κ s' ot' ideal (track s' ot') (getSlotTape τ₂ s' ot') r' := fun s' ot' r' => by
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩
      exact hEffB_self r'
    · rw [hTrNe s' ot' (not_and_or.mp h), hTapeNe s' ot' (not_and_or.mp h)]
  have hOtherTape : ∀ s' ot',
      (getSlotTape τ₁ s' ot').a = (getSlotTape τ₂ s' ot').a ∧
      (getSlotTape τ₁ s' ot').cS = (getSlotTape τ₂ s' ot').cS := fun s' ot' => by
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨hOtherSelf.1, hOtherSelf.2.1⟩
    · rw [hTapeNe s' ot' (not_and_or.mp h)]
      exact ⟨rfl, rfl⟩
  have hEffU : ∀ s' ot', effU s' ot' ideal (track' s' ot') (getSlotTape τ₁ s' ot') =
      effU s' ot' ideal (track s' ot') (getSlotTape τ₂ s' ot') := fun s' ot' => by
    by_cases h : s' = sender ∧ ot' = otId
    · rcases h with ⟨rfl, rfl⟩
      simp only [effU, hTrU.1, hTrU.2, hOtherSelf.2.2]
    · rw [hTrNe s' ot' (not_and_or.mp h), hTapeNe s' ot' (not_and_or.mp h)]
  obtain ⟨hA, hCS, hY⟩ := effA_cs_y_congr (c := cap κ) τ₁ τ₂ hAB hBitsEq hFOT rfl (fun _ _ => rfl)
    hTrNe hTrSend hEffB hOtherTape
  have hZOther : ∀ s' ot', (s' ≠ sender ∨ ot' ≠ otId) →
      effZ C (cap κ) κ s' ot' sim' ideal (track' s' ot') (getSlotTape τ₁ s' ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot') :=
    fun s' ot' hne =>
    funext fun j' => by
      unfold effZ effBlockY
      dsimp only
      by_cases hj' : j' < majWidth κ
      · simp only [hj', ↓reduceIte]
        rw [xorRange_congr fun k' _ => hY s' ot' _, hTrNe s' ot' hne, hTapeNe s' ot' hne]
      · simp only [hj', ↓reduceIte]
  dsimp only [real₂, realOf, ComOTHybridState.setRecv]
  rw [RealFlatState.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [ComOTHybridState.mk.injEq]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · funext s' ot'
      have hmkS : ∀ d0 nR nP,
          realSenderData C (cap κ) κ s' ot' sim' ideal (track' s' ot') (getSlotTape τ₁ s' ot') d0 nR
            nP =
            realSenderData C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot') d0 nR
              nP := fun d0 nR nP => by
        unfold realSenderData
        simp only [hA, hCS]
      unfold realSenderPhase
      simp only [hS, hmkS]
    · funext s' ot'
      by_cases hEq : s' = sender ∧ ot' = otId
      · rcases hEq with ⟨rfl, rfl⟩
        simp [newPh]
      · have hne : s' ≠ sender ∨ ot' ≠ otId := not_and_or.mp hEq
        rw [update₂_of_ne _ sender s' otId ot' _ hne]
        have hmkR : ∀ d0 nb ny hu nw,
            realRecvData C (cap κ) κ s' ot' sim' ideal (track' s' ot') (getSlotTape τ₁ s' ot') d0 nb
              ny hu nw =
              realRecvData C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ₂ s' ot') d0 nb
                ny hu nw := fun d0 nb ny hu nw => by
          unfold realRecvData effWire
          simp only [hEffB s' ot', hY s' ot', hEffU s' ot', hZOther s' ot' hne]
        unfold realRecvPhase
        simp only [hRNe s' ot' hne, hmkR]
  · rw [HComAndState.mk.injEq, HCom2State.mk.injEq]
    refine ⟨funext fun p => ?_, by funext p idD; simp only [hAnd]⟩
    by_cases hpr : p = r
    · subst hpr
      rw [Function.update_self]
      dsimp only [newBank, real₂, realOf]
      unfold realBank
      rw [hBankSelf]
      simp only [r, hr, ↓reduceIte, HComState.mk.injEq, true_and, and_true]
      exact funext fun id => (realBank_bits_eq_preWire hInv hNeAb hWire0 τ₁ τ₂ hA hCS hEffB hY
        hEffU hZOther r hr id).symm
    · rw [Function.update_of_ne hpr]
      unfold realBank
      by_cases hpC : p ∈ C
      · simp [hpC, hBankNe p hpr]
      · simp only [hpC, ↓reduceIte, hBankNe p hpr, HComState.mk.injEq, true_and, and_true]
        exact funext fun id => (realBank_bits_eq_preWire hInv hNeAb hWire0 τ₁ τ₂ hA hCS hEffB hY
          hEffU hZOther p hpC id).symm
  · funext dir sid
    unfold realFotEntry
    simp only [hFOT, hA, hEffB]

private def coinSendStepReal (κ : ℕ) (sender : Fin 2) (otId idx : ℕ) (cR : Bool)
    (real : RealFlatState) : RealFlatState :=
  let nextPh := match real.hyb.recvPhase sender otId with
    | .coinSend rd _ =>
      let rd' : RecvOTData := { rd with cRBits := Function.update rd.cRBits idx cR }
      if idx + 1 < numPairs κ then RecvOTPhase.coinSend rd' (idx + 1) else .auditStep rd' 0
    | ph => ph
  { real with hyb := (real.hyb.setCoinR sender otId idx cR).setRecv sender otId nextPh }

private theorem coinSend_leaf {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .coinSend d idx)
    (cR bAud : Bool) (τ₁ τ₂ : FullTape (otCap κ) κ)
    (hEffB_self : ∀ r',
      let d' : SimRecvData :=
        { d with cRBits := Function.update d.cRBits idx cR,
                 audBBits := Function.update d.audBBits idx bAud }
      let next := if idx + 1 < numPairs κ then SimRecvPhase.coinSend d' (idx + 1)
        else .auditStep d' 0
      let sim' := (sim.setCoinR sender otId idx cR).setRecv sender otId next
      let track' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.recvStep sender otId))) sim sim' track
      effB C κ sender otId ideal (track' sender otId) (getSlotTape τ₁ sender otId) r' =
        effB C κ sender otId ideal (track sender otId) (getSlotTape τ₂ sender otId) r')
    (hTapeNe : ∀ s' ot', s' ≠ sender ∨ ot' ≠ otId → getSlotTape τ₁ s' ot' = getSlotTape τ₂ s' ot')
    (hOtherSelf : (getSlotTape τ₁ sender otId).a = (getSlotTape τ₂ sender otId).a ∧
      (getSlotTape τ₁ sender otId).cS = (getSlotTape τ₂ sender otId).cS ∧
      (getSlotTape τ₁ sender otId).u = (getSlotTape τ₂ sender otId).u) :
    let d' : SimRecvData :=
      { d with cRBits := Function.update d.cRBits idx cR,
               audBBits := Function.update d.audBBits idx bAud }
    let next := if idx + 1 < numPairs κ then SimRecvPhase.coinSend d' (idx + 1) else .auditStep d' 0
    let sim' := (sim.setCoinR sender otId idx cR).setRecv sender otId next
    let track' := updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.recvStep sender otId))) sim sim' track
    coinSendStepReal κ sender otId idx cR (realOf C (cap κ) (otCap κ) κ sim ideal track τ₂) =
      realOf C (cap κ) (otCap κ) κ sim' ideal track' τ₁ := by
  intro d' next sim' track'
  have hTrEq : track' = track.set sender otId
      (updateTrackRecvStep C (cap κ) κ sender otId sim sim' (track sender otId)) := by
    simp [track', updateTrack, hr, hot]
  have hTrProps : (track' sender otId).sCS = (track sender otId).sCS ∧
      (track' sender otId).sCR = (track sender otId).sCR ∧
      (track' sender otId).sDelta = (track sender otId).sDelta ∧
      (track' sender otId).sAlign0 = (track sender otId).sAlign0 ∧
      (track' sender otId).sAlign1 = (track sender otId).sAlign1 ∧
      (track' sender otId).sDBit = (track sender otId).sDBit ∧
      (track' sender otId).sE0 = (track sender otId).sE0 ∧
      (track' sender otId).sE1 = (track sender otId).sE1 ∧
      (track' sender otId).sOpenedCoin = (track sender otId).sOpenedCoin ∧
      (track' sender otId).sOpenedAlign = (track sender otId).sOpenedAlign ∧
      (track' sender otId).sOpenedE = (track sender otId).sOpenedE ∧
      (track' sender otId).pivot = (track sender otId).pivot ∧
      (track' sender otId).rOpenedD = (track sender otId).rOpenedD ∧
      (track' sender otId).rDBit = (track sender otId).rDBit := by
    rw [hTrEq]
    simp only [MidTrack.set, Function.update_self, updateTrackRecvStep, hph,
      sim', ComOTSimState.setRecv, ComOTSimState.setCoinR, Function.update_self, Option.getD_some]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hFrame := realOf_recv_preWire_frame hInv hr (by simp [hph]) (by simp [hph, recvWireLim])
    (sim' := sim') (track' := track') rfl rfl rfl rfl
    (fun s' ot' hne => setRecv_ne (sim.setCoinR sender otId idx cR) sender s' otId ot' next hne)
    (fun _ _ => rfl) rfl
    (fun s' ot' hne => by rw [hTrEq]; exact MidTrack.set_ne track sender s' otId ot' _ hne)
    ⟨hTrProps.1, hTrProps.2.1, hTrProps.2.2.1, hTrProps.2.2.2.1, hTrProps.2.2.2.2.1,
      hTrProps.2.2.2.2.2.1, hTrProps.2.2.2.2.2.2.1, hTrProps.2.2.2.2.2.2.2.1,
      hTrProps.2.2.2.2.2.2.2.2.1, hTrProps.2.2.2.2.2.2.2.2.2.1, hTrProps.2.2.2.2.2.2.2.2.2.2.1,
      hTrProps.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hTrProps.2.2.2.2.2.2.2.2.2.2.2.2 τ₁ τ₂ hEffB_self hTapeNe hOtherSelf
  rw [hFrame]
  have hBankId : Function.update (realOf C (cap κ) (otCap κ) κ sim ideal track τ₂).hcom.hcom.bank
      (1 - sender) { (realOf C (cap κ) (otCap κ) κ sim ideal track τ₂).hcom.hcom.bank (1 - sender)
        with opened := fun l => if l.all (· < cap κ) then
          (ideal.hcomAnd.hcom.bank (1 - sender)).opened l
          else (sim'.simHCom.hcom.bank (1 - sender)).opened l } =
      (realOf C (cap κ) (otCap κ) κ sim ideal track τ₂).hcom.hcom.bank := by
    funext p
    by_cases hp : p = 1 - sender
    · subst hp
      simp [realOf, realBank, hr, sim', ComOTSimState.setRecv, ComOTSimState.setCoinR]
    · exact Function.update_of_ne hp _ _
  dsimp only [coinSendStepReal]
  have hPhSim : (realOf C (cap κ) (otCap κ) κ sim ideal track τ₂).hyb.recvPhase sender otId =
      .coinSend (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ₂ sender otId) d (numRots κ) (numRots κ) false 0) idx := by
    simp [realOf, realRecvPhase, hr, hph]
  rw [hPhSim, hBankId]
  have hY : ∀ r', effY C (cap κ) κ sender otId sim' ideal (track' sender otId)
      (getSlotTape τ₁ sender otId) r' =
      effY C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ₂ sender otId) r' := fun r' => by
    unfold effY
    dsimp only
    rw [hEffB_self r']
    split_ifs
    · rfl
    · exact effA_congr_fields rfl rfl rfl rfl hTrProps.1 hTrProps.2.1 hTrProps.2.2.1
        hTrProps.2.2.2.1 hTrProps.2.2.2.2.1 hTrProps.2.2.2.2.2.1 hTrProps.2.2.2.2.2.2.1
        hTrProps.2.2.2.2.2.2.2.1 hTrProps.2.2.2.2.2.2.2.2.2.1 hTrProps.2.2.2.2.2.2.2.2.2.2.1
        hTrProps.2.2.2.2.2.2.2.2.2.2.2.1 hOtherSelf.1 r' _
  have hDataEq : realRecvData C (cap κ) κ sender otId sim' ideal (track' sender otId)
      (getSlotTape τ₁ sender otId) d' (numRots κ) (numRots κ) false 0 =
      { realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ₂ sender otId) d (numRots κ) (numRots κ) false 0 with
        cRBits := Function.update d.cRBits idx cR } := by
    dsimp -zeta only [d']
    unfold realRecvData
    dsimp -zeta only
    congr 1
    · exact funext fun r' => by
        dsimp only
        by_cases hlt : r' < numRots κ
        · simp only [hlt, ↓reduceIte]
          exact hEffB_self r'
        · simp only [hlt, ↓reduceIte]
    · exact funext fun r' => by
        dsimp only
        by_cases hlt : r' < numRots κ
        · simp only [hlt, ↓reduceIte]
          exact hY r'
        · simp only [hlt, ↓reduceIte]
  rw [RealFlatState.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  dsimp only [ComOTHybridState.setRecv, ComOTHybridState.setCoinR]
  congr 1
  congr 1
  congr 1
  simp only [realRecvPhase, hr, ↓reduceIte,
    show sim'.simRecv sender otId = next by simp [sim', ComOTSimState.setRecv]]
  dsimp only [next]
  by_cases hlt : idx + 1 < numPairs κ
  · simp only [hlt, ↓reduceIte]
    exact congrArg (RecvOTPhase.coinSend · (idx + 1)) hDataEq.symm
  · simp only [hlt, ↓reduceIte]
    exact congrArg (RecvOTPhase.auditStep · 0) hDataEq.symm

private theorem midKernel_recvStep_coinSend {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .coinSend d idx) :
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let cR ← ProbOracleComp.sample unifBool
      let bAud ← if sender ∈ C then ProbOracleComp.sample unifBool else pure false
      let d' : SimRecvData :=
        { d with cRBits := Function.update d.cRBits idx cR,
                 audBBits := Function.update d.audBBits idx bAud }
      let next := if idx + 1 < numPairs κ then .coinSend d' (idx + 1) else .auditStep d' 0
      return (.coinR (some cR), (sim.setCoinR sender otId idx cR).setRecv sender otId next)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.recvStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro simComp
  have hR0 := hInv.recvSlot sender hr otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hR0.idxBounds
  have hdec := decodePair_lt hidx
  have hCS0 : (track sender otId).rCoinSent = idx := by simpa [hph] using hR0.rCoinSentEq
  have hDel0 : (track sender otId).rOpenedDelta = 0 := by simpa [hph] using hR0.rOpenedDeltaEq
  have hLHS : (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        (ProbOracleComp.runWith (realSubOracle C)
            (handleRecvStep (cap κ) κ sender otId real.hyb)
            (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
          ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      unifBool.eval.bind fun cR =>
        (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
          ((.inr (.inl (.coinR (some cR))) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (coinSendStepReal κ sender otId idx cR (realOf C (cap κ) (otCap
              κ) κ sim ideal track τ))) := by
    have hPt : ∀ τ : FullTape (otCap κ) κ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        (ProbOracleComp.runWith (realSubOracle C)
            (handleRecvStep (cap κ) κ sender otId real.hyb)
            (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
          ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
        unifBool.eval.map fun cR =>
          ((.inr (.inl (.coinR (some cR))) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C (coinSendStepReal κ sender otId idx cR real)) := by
      intro τ real
      have hPh : real.hyb.recvPhase sender otId =
          .coinSend (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0) idx := by
        simp [real, realOf, realRecvPhase, hr, hph]
      simp only [handleRecvStep, hPh, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
      erw [PMF.bind_pure_comp]
      refine congrArg (PMF.map · _) (funext fun cR => ?_)
      dsimp only [coinSendStepReal]
      simp only [hPh]
    simp_rw [hPt]
    rw [show (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
          unifBool.eval.map fun cR =>
            ((.inr (.inl (.coinR (some cR))) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C (coinSendStepReal κ sender otId idx cR (realOf C (cap κ) (otCap
                κ) κ sim ideal track τ)))) =
        (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
          unifBool.eval.bind fun cR => PMF.pure
            ((.inr (.inl (.coinR (some cR))) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C (coinSendStepReal κ sender otId idx cR (realOf C (cap κ) (otCap
                κ) κ sim ideal track τ)))) from rfl]
    pmf_swap
  rw [hLHS]
  let simOf : Bool → Bool → ComOTSimState := fun cR bAud =>
    let d' : SimRecvData :=
      { d with cRBits := Function.update d.cRBits idx cR,
               audBBits := Function.update d.audBBits idx bAud }
    let next := if idx + 1 < numPairs κ then SimRecvPhase.coinSend d' (idx + 1) else .auditStep d' 0
    (sim.setCoinR sender otId idx cR).setRecv sender otId next
  by_cases hsC : sender ∈ C
  · dsimp only [simComp]
    simp only [hsC, ↓reduceIte, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine congrArg (unifBool.eval.bind ·) (funext fun cR => ?_)
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let cSCom := ((sim.simHCom.hcom.bank sender).bits (cSSlot (cap κ) κ otId j k)).getD false
    let cBit := cSCom ^^ cR
    let rAud := rotIdx κ j k cBit
    have hrAudLt : rAud < numRots κ := rotIdx_lt hdec.1 hdec.2 cBit
    let L := lensB (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨rAud, hrAudLt⟩
    have hSwap := L.uniform_bind_of_set (H := fun (_ : Bool) τ' =>
      ((.inr (.inl (.coinR (some cR))) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (coinSendStepReal κ sender otId idx cR (realOf C (cap κ) (otCap κ) κ
          sim ideal track τ'))))
    rw [hSwap]
    refine congrArg (unifBool.eval.bind ·) (funext fun bAud =>
      congrArg (PMF.map · _) (funext fun τ =>
        congrArg (fun s => ((.inr (.inl (.coinR (some cR))) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C s)) ?_))
    let sim' := simOf cR bAud
    let track' := updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.recvStep sender otId))) sim sim' track
    have hTP := lensB_tape_props (sender := sender) (ot := ⟨otId, hot⟩) (r₁ := ⟨rAud, hrAudLt⟩)
      (v := bAud) τ
    refine coinSend_leaf hInv hr hot hph cR bAud τ (L.set τ bAud) (fun r' => ?_) hTP.1 hTP.2
    have hTrS : (track' sender otId).rCoinSent = idx + 1 ∧
        (track' sender otId).rAudSide = Function.update (track sender otId).rAudSide idx cBit ∧
        (track' sender otId).rAudB = Function.update (track sender otId).rAudB idx bAud ∧
        (track' sender otId).rOpenedDelta = 0 := by
      simp only [track', updateTrack, hr, not_false_eq_true, hot, and_self, ↓reduceIte,
        MidTrack.set, Function.update_self, updateTrackRecvStep, hph, hsC, sim', simOf,
        ComOTSimState.setRecv, ComOTSimState.setCoinR, Option.getD_some, hDel0]
      split_ifs <;> simp [cBit, cSCom, j, k]
    change effB C κ sender otId ideal (track' sender otId) (getSlotTape τ sender otId) r' = _
    exact effB_lensB_flip_eq hot hidx cBit bAud τ r' (by simp [hsC, hCS0])
      (by simp [hsC, hTrS.1]) hDel0 hTrS.2.2.2 hTrS.2.1 hTrS.2.2.1
  · dsimp only [simComp]
    rw [ProbOracleComp.runWith_sample_bind]
    simp only [hsC, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine congrArg (unifBool.eval.bind ·) (funext fun cR =>
      congrArg (PMF.map · _) (funext fun τ =>
        congrArg (fun s => ((.inr (.inl (.coinR (some cR))) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C s)) ?_))
    refine coinSend_leaf hInv hr hot hph cR false τ τ (fun r' => ?_) (fun _ _ _ => rfl)
      ⟨rfl, rfl, rfl⟩
    unfold effB effU
    simp [updateTrack, hr, hot, MidTrack.set, updateTrackRecvStep, hph, hsC]

/-! ### Phase 5: `auditStep` (deterministic when `sender ∈ C`; lazy `bAud` when `sender ∉ C`) -/

private def auditStepReal (c κ : ℕ) (sender : Fin 2) (otId idx : ℕ) (cSVal : Bool)
    (d : SimRecvData) (a0Val a1Val bAud yAud : Bool) (real : RealFlatState) : RealFlatState :=
  let j := (decodePair κ idx).1
  let k := (decodePair κ idx).2
  let r := 1 - sender
  let cBit := cSVal ^^ d.cRBits idx
  let b0 := real.hcom.hcom.bank r
  let op' := Function.update (Function.update b0.opened
    [bSlot c κ otId j k cBit] (some bAud))
    [ySlot c κ otId j k cBit] (some yAud)
  let nextPh := match real.hyb.recvPhase sender otId with
    | .auditStep rd _ =>
      if yAud == (if bAud then a1Val else a0Val) then
        let rd' : RecvOTData := { rd with cSBits := Function.update rd.cSBits idx cSVal }
        if idx + 1 < numPairs κ then RecvOTPhase.auditStep rd' (idx + 1)
        else .stage1Init rd'
      else .aborted
    | ph => ph
  { real with
    hyb := real.hyb.setRecv sender otId nextPh
    hcom := { real.hcom with
      hcom := { bank := Function.update real.hcom.hcom.bank r { b0 with opened := op' } } } }

private theorem auditStep_open_realPt {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .auditStep d idx)
    (hDel1 : (sim.simHCom.hcom.bank sender).openDelivered
      [cSSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2] = true)
    {cSVal : Bool}
    (hcs : (sim.simHCom.hcom.bank sender).opened
      [cSSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2] = some cSVal)
    (hDel2 : (sim.simHCom.hcom.bank sender).openDelivered
      [a0Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        true ∧
      (sim.simHCom.hcom.bank sender).openDelivered
      [a1Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        true)
    {a0Val a1Val : Bool}
    (ha0 : (sim.simHCom.hcom.bank sender).opened
      [a0Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        some a0Val)
    (ha1 : (sim.simHCom.hcom.bank sender).opened
      [a1Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        some a1Val)
    (τ : FullTape (otCap κ) κ) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let cBit := cSVal ^^ d.cRBits idx
    let rIdx := rotIdx κ j k cBit
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let bAud := effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId) rIdx
    let yAud :=
        effY C (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) rIdx
    (ProbOracleComp.runWith (realSubOracle C)
        (handleRecvStep (cap κ) κ sender otId real.hyb)
        (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
      ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (auditStepReal (cap κ) κ sender otId idx cSVal d a0Val a1Val bAud yAud
        real)) := by
  intro j k cBit rIdx real bAud yAud
  let lcs := [cSSlot (cap κ) κ otId j k]
  let r := 1 - sender
  obtain ⟨_, hdec, _, _, _, _, _, hrIdxLt⟩ := auditStep_open_meta hInv hr hot hph hDel1 hDel2
  have hLcsNU : lcs.all (· < cap κ) = false := by
    simp [lcs, cSSlot, otBase]
    omega
  have hD_j : idx / privRep κ = j := rfl
  have hD_k : idx % privRep κ = k := rfl
  have hQOp := fun l hNU τ' => recv_queryOpen_nonUser (C := C) (cap := cap) (otCap := otCap)
    (κ := κ) (sim := sim) (ideal := ideal) (track := track) (sender := sender) (l := l) hNU τ'
  have hrdCR : ∀ (τ : FullTape (otCap κ) κ), (realRecvData C (cap κ) κ sender otId sim ideal
      (track sender otId) (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0).cRBits
        idx = d.cRBits idx := fun _ => rfl
  let la0 := [a0Slot (cap κ) κ otId j k cBit]
  let la1 := [a1Slot (cap κ) κ otId j k cBit]
  have hLa0NU : la0.all (· < cap κ) = false := by
    simp [la0, a0Slot, otBase]
    omega
  have hLa1NU : la1.all (· < cap κ) = false := by
    simp [la1, a1Slot, otBase]
    omega
  have hAb2RF : ((if (sim.simHCom.hcom.bank sender).openDelivered la0 then
        ((sim.simHCom.hcom.bank sender).opened la0).map (HComAndOutput.openedLin la0)
        else if (sim.simHCom.hcom.bank sender).aborted then some .aborted else none) ==
          some .aborted ||
      (if (sim.simHCom.hcom.bank sender).openDelivered la1 then
        ((sim.simHCom.hcom.bank sender).opened la1).map (HComAndOutput.openedLin la1)
        else if (sim.simHCom.hcom.bank sender).aborted then some .aborted else none) ==
          some .aborted) = false := by
    simp [show (sim.simHCom.hcom.bank sender).openDelivered la0 = true from hDel2.1,
      show (sim.simHCom.hcom.bank sender).openDelivered la1 = true from hDel2.2,
      openedLin_beq_aborted_false]
  have ha0' : (sim.simHCom.hcom.bank sender).opened la0 = some a0Val := ha0
  have ha1' : (sim.simHCom.hcom.bank sender).opened la1 = some a1Val := ha1
  have hBOcc : ((sim.simHCom.hcom.bank r).bits (bSlot (cap κ) κ otId j k cBit)).isSome = true :=
    (recv_bSlot_occ hInv hr cBit hot hdec.1 hdec.2 true (by simp [hph])
      (by simp only [hph, recvBLim, decide_eq_true_eq]; exact hrIdxLt)).2.2
  have hYOcc : ((sim.simHCom.hcom.bank r).bits (ySlot (cap κ) κ otId j k cBit)).isSome = true :=
    (recv_ySlot_occ hInv hr cBit hot hdec.1 hdec.2 true (by simp [hph])
      (by simp only [hph, recvYLim, decide_eq_true_eq]; exact hrIdxLt)).2.2
  have hPh : real.hyb.recvPhase sender otId =
      .auditStep (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0) idx := by
    simp [real, realOf, realRecvPhase, hr, hph]
  have hrdB' : (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0).bBits
      (rotIdx κ j k (cSVal ^^ d.cRBits idx)) = bAud := by
    simp [realRecvData, show rotIdx κ j k (cSVal ^^ d.cRBits idx) < numRots κ from hrIdxLt,
      bAud, rIdx, cBit]
  have hrdY' : (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
      (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0).yBits
      (rotIdx κ j k (cSVal ^^ d.cRBits idx)) = yAud := by
    simp [realRecvData, show rotIdx κ j k (cSVal ^^ d.cRBits idx) < numRots κ from hrIdxLt,
      yAud, rIdx, cBit]
  have hBitB : (real.hcom.hcom.bank (1 - sender)).bits (bSlot (cap κ) κ otId j k cBit) =
      some bAud := by
    have hSc := effScratchBit_bSlot (otId := otId) C (cap κ) (otCap κ) κ sim ideal
      track τ sender hdec.1 hdec.2 cBit
    simp [real, realOf, realBank, r, hr, show ¬(bSlot (cap κ) κ otId j k cBit < cap κ) by
      unfold bSlot otBase; omega, hBOcc, hSc, bAud, rIdx, j, k]
  have hBitY : (real.hcom.hcom.bank (1 - sender)).bits (ySlot (cap κ) κ otId j k cBit) =
      some yAud := by
    have hSc := effScratchBit_ySlot (otId := otId) C (cap κ) (otCap κ) κ sim ideal
      track τ sender hdec.1 hdec.2 cBit
    simp [real, realOf, realBank, r, hr, show ¬(ySlot (cap κ) κ otId j k cBit < cap κ) by
      unfold ySlot otBase; omega, hYOcc, hSc, yAud, rIdx, j, k]
  have hDel1' : (sim.simHCom.hcom.bank sender).openDelivered lcs = true := hDel1
  have hcs' : (sim.simHCom.hcom.bank sender).opened lcs = some cSVal := hcs
  have hDel2a' : (sim.simHCom.hcom.bank sender).openDelivered la0 = true := hDel2.1
  have hDel2b' : (sim.simHCom.hcom.bank sender).openDelivered la1 = true := hDel2.2
  simp only [handleRecvStep, hPh, hD_j, hD_k, hrdCR,
    ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, real]
  rw [hQOp lcs hLcsNU τ]
  simp only [hDel1', hcs', ↓reduceIte, Option.map_some, PMF.pure_bind,
    ProbOracleComp.runWith_bind, realSubOracle_qHCom hr]
  rw [hQOp la0 hLa0NU τ, hQOp la1 hLa1NU τ]
  simp only [hAb2RF, Bool.false_eq_true, ↓reduceIte]
  simp only [hDel2a', hDel2b', ha0', ha1', ↓reduceIte, Option.map_some,
    ProbOracleComp.runWith_bind, realSubOracle_qHCom hr, PMF.pure_bind, hrdB', hrdY']
  by_cases hM : (yAud == (if bAud = true then a1Val else a0Val)) = true <;> (
    simp only [hM, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    congr 1
    congr 1
    congr 1
    dsimp only [auditStepReal, r, cBit, HComAndState.stepInput, HCom2State.stepInput,
      HComState.stepSender, HComState.allCommitted, xorBits]
    dsimp only [real, cBit] at hPh hBitB hBitY
    simp only [hPh, hM, Bool.false_eq_true, Function.update_self, hBitB, hBitY, List.all_cons,
      List.all_nil, Option.isSome_some, Bool.and_self, ↓reduceIte, List.foldl_cons, List.foldl_nil,
      Option.getD_some, Bool.false_xor, Function.update_idem]
    rfl)

private theorem midKernel_recvStep_auditStep_open_corrupt {C : Finset (Fin 2)} {cap otCap : ℕ →
    ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .auditStep d idx)
    (hDel1 : (sim.simHCom.hcom.bank sender).openDelivered
      [cSSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2] = true)
    {cSVal : Bool}
    (hcs : (sim.simHCom.hcom.bank sender).opened
      [cSSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2] = some cSVal)
    (hDel2 : (sim.simHCom.hcom.bank sender).openDelivered
      [a0Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        true ∧
      (sim.simHCom.hcom.bank sender).openDelivered
      [a1Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        true)
    {a0Val a1Val : Bool}
    (ha0 : (sim.simHCom.hcom.bank sender).opened
      [a0Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        some a0Val)
    (ha1 : (sim.simHCom.hcom.bank sender).opened
      [a1Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        some a1Val)
    (hsC : sender ∈ C) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let lcs := [cSSlot (cap κ) κ otId j k]
    let sBank := sim.simHCom.hcom.bank sender
    let r := 1 - sender
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if !sBank.openDelivered lcs && sBank.aborted then do
        let _ ← queryNet (.inr (.abortOT sender otId r))
        return (.ack, sim.setRecv sender otId .aborted)
      else if sBank.openDelivered lcs then
        match sBank.opened lcs with
        | some cSVal =>
          let cBit := cSVal ^^ d.cRBits idx
          let la0 := [a0Slot (cap κ) κ otId j k cBit]
          let la1 := [a1Slot (cap κ) κ otId j k cBit]
          if (!sBank.openDelivered la0 && sBank.aborted) ||
              (!sBank.openDelivered la1 && sBank.aborted) then do
            let _ ← queryNet (.inr (.abortOT sender otId r))
            return (.ack, sim.setRecv sender otId .aborted)
          else if sBank.openDelivered la0 && sBank.openDelivered la1 then
            match sBank.opened la0, sBank.opened la1 with
            | some a0Val, some a1Val => do
              let (bAud, yAud) ← if sender ∈ C then
                  let b := d.audBBits idx
                  let st := (sim.simFOT sender ⟨otId, j, k, cBit⟩).getD {}
                  let y := match st.senderMsgs with | some msgs => msgs.select b | none => false
                  pure (b, y)
                else
                  (do
                    let b ← ProbOracleComp.sample unifBool
                    pure (b, if b then a1Val else a0Val))
              let s1 := (sim.openSlot r [bSlot (cap κ) κ otId j k cBit] bAud).openSlot
                r [ySlot (cap κ) κ otId j k cBit] yAud
              if yAud == (if bAud then a1Val else a0Val) then
                let d' : SimRecvData := { d with cSBits := Function.update d.cSBits idx cSVal }
                let next := if idx + 1 < numPairs κ then .auditStep d' (idx + 1) else .stage1Init d'
                return (.ack, s1.setRecv sender otId next)
              else do
                let _ ← queryNet (.inr (.abortOT sender otId r))
                return (.ack, s1.setRecv sender otId .aborted)
            | _, _ => return (.ack, sim)
          else return (.ack, sim)
        | none => return (.ack, sim)
      else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.recvStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro j k lcs sBank r simComp
  have hR0 := hInv.recvSlot sender hr otId hot
  obtain ⟨hidx, hdec, hPairEq0, hCoinAll, _, hAb1F0, hAb2F0, _⟩ :=
    auditStep_open_meta hInv hr hot hph hDel1 hDel2
  have hPairEq : pairIdx κ j k = idx := hPairEq0
  have hAb1F : (!sBank.openDelivered lcs && sBank.aborted) = false := hAb1F0
  have hAb2F' : ((!sBank.openDelivered [a0Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] &&
      sBank.aborted) ||
      (!sBank.openDelivered [a1Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] &&
        sBank.aborted)) = false := hAb2F0
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  have hD_k : idx % privRep κ = k := rfl
  let cBit := cSVal ^^ d.cRBits idx
  let rIdx := rotIdx κ j k cBit
  have hRealPt := auditStep_open_realPt hInv hr hot hph hDel1 hcs hDel2 ha0 ha1
  have hXorCS := ((hInv.bankRel sender).corruptOpenedXor hsC lcs cSVal hcs).2
  simp only [lcs, xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hXorCS
  have hTM := hT0.2.1 hsC idx (hCoinAll ▸ hidx)
  dsimp only [decodePair] at hTM
  have hcBitEq : cBit = (track sender otId).rAudSide idx := by
    dsimp only [cBit]
    rw [hTM.1, hXorCS]
  let bAud := d.audBBits idx
  let yAud := match ((sim.simFOT sender ⟨otId, j, k, cBit⟩).getD {}).senderMsgs with
    | some msgs => msgs.select bAud | none => false
  have hBYConst : ∀ (τ : FullTape (otCap κ) κ),
      effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId) rIdx = bAud ∧
      effY C (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) rIdx =
        yAud := by
    intro τ
    have hB : effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId) rIdx =
        bAud := by
      unfold effB
      rw [decodeRot_rotIdx hdec.2 cBit]
      dsimp only
      simp [hsC, hD_k, hPairEq, hCoinAll, hidx, hcBitEq, hTM.2, bAud]
    refine ⟨hB, ?_⟩
    unfold effY
    rw [decodeRot_rotIdx hdec.2 cBit]
    dsimp only
    simp only [hsC, ↓reduceIte, hD_k, hB, yAud]
    rfl
  let s1 := (sim.openSlot r [bSlot (cap κ) κ otId j k cBit] bAud).openSlot
    r [ySlot (cap κ) κ otId j k cBit] yAud
  have hPh : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvPhase sender otId =
      .auditStep (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0) idx := fun τ => by
    simp [realOf, realRecvPhase, hr, hph]
  have hOpenEq : ∀ (nextPh : SimRecvPhase) (ideal' : ComOTState)
      (hH : ideal'.hcomAnd = ideal.hcomAnd)
      (hOT : ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub ∧
        (ideal'.otSlots s ot).recvSub = (ideal.otSlots s ot).recvSub ∧
        (ideal'.otSlots s ot).outputBit = (ideal.otSlots s ot).outputBit)
      (τ : FullTape (otCap κ) κ),
      let sim' := s1.setRecv sender otId nextPh
      let real₂ := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let newBank : HComState := { real₂.hcom.hcom.bank r with
        opened := Function.update (Function.update (real₂.hcom.hcom.bank r).opened
          [bSlot (cap κ) κ otId j k cBit] (some bAud))
          [ySlot (cap κ) κ otId j k cBit] (some yAud) }
      realOf C (cap κ) (otCap κ) κ sim' ideal' track τ =
        { real₂ with
          hyb := real₂.hyb.setRecv sender otId
            (realRecvPhase C (cap κ) κ sender otId sim' ideal' (track sender otId)
              (getSlotTape τ sender otId))
          hcom := { real₂.hcom with
            hcom := { bank := Function.update real₂.hcom.hcom.bank r newBank } } } := by
    intro nextPh ideal' hH hOT τ sim' real₂ newBank
    have hBitsSim' : ∀ p, (sim'.simHCom.hcom.bank p).bits = (sim.simHCom.hcom.bank p).bits :=
      fun p => by
        by_cases hp : p = r <;>
          simp [sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank, hp]
    have hZ : ∀ s' ot', effZ C (cap κ) κ s' ot' sim' ideal' (track s' ot') (getSlotTape τ s' ot') =
        effZ C (cap κ) κ s' ot' sim ideal (track s' ot') (getSlotTape τ s' ot') :=
      fun s' ot' => funext fun j' => by
        unfold effZ effBlockY
        dsimp only
        by_cases hj' : j' < majWidth κ
        · simp only [hj', ↓reduceIte]
          have hUeq : effU s' ot' ideal' (track s' ot') (getSlotTape τ s' ot') =
              effU s' ot' ideal (track s' ot') (getSlotTape τ s' ot') := by
            unfold effU idealChoiceBit
            rw [hH, (hOT s' ot').2.1]
          rw [hUeq]
          exact congrArg (· ^^ _) (xorRange_congr fun k' _ => by
            unfold effY effB effU idealChoiceBit
            dsimp only
            rw [hH, (hOT s' ot').2.1]
            by_cases hs' : s' ∈ C
            · simp only [hs', ↓reduceIte]
              rfl
            · simp only [hs', ↓reduceIte]
              exact effA_congr_fields (sim₁ := sim') (sim₂ := sim) rfl
                (congrFun (hBitsSim' (1 - s')) _) hH (hOT s' ot').1
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ _)
        · simp only [hj', ↓reduceIte]
    have hOpen := realOf_recv_open_phase (sim := sim) (sim' := sim') (ideal := ideal)
      (ideal' := ideal') (track := track) (track' := track) hr rfl rfl rfl rfl
      (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' nextPh hne)
      (fun q hq => by simp [r, sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.setBank, Function.update_of_ne hq])
      (by simp [r, sim', s1, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank])
      rfl hH hOT (fun _ _ _ => rfl)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ τ τ
      (fun s' ot' r' => by unfold effB effU idealChoiceBit; rw [hH, (hOT s' ot').2.1])
      (fun s' ot' => by unfold effU idealChoiceBit; rw [hH, (hOT s' ot').2.1])
      hZ (fun _ _ => ⟨rfl, rfl⟩)
    rw [hOpen, auditStep_open_bank_eq hr otId j k cBit bAud yAud nextPh τ]
  have hDel1' : sBank.openDelivered lcs = true := hDel1
  have hcs' : sBank.opened lcs = some cSVal := hcs
  have hDel2a' : sBank.openDelivered [a0Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] =
      true := hDel2.1
  have hDel2b' : sBank.openDelivered [a1Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] =
      true := hDel2.2
  have ha0' : sBank.opened [a0Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] = some a0Val := ha0
  have ha1' : sBank.opened [a1Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] = some a1Val := ha1
  by_cases hM : (yAud == (if bAud then a1Val else a0Val)) = true
  · let d' : SimRecvData := { d with cSBits := Function.update d.cSBits idx cSVal }
    let next := if idx + 1 < numPairs κ then SimRecvPhase.auditStep d' (idx + 1)
      else .stage1Init d'
    let sim' := s1.setRecv sender otId next
    refine recvStep_pure_pointwise (sim' := sim') (ideal' := ideal) (track' := track) (rOut := .ack)
      (by
        simp only [simComp, hAb1F, Bool.false_eq_true, ↓reduceIte]
        simp only [hDel1', hcs', ↓reduceIte, hAb2F', Bool.false_eq_true]
        simp only [hDel2a', hDel2b', Bool.and_self, ↓reduceIte, ha0', ha1', hsC,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
        simp only [bAud, yAud, cBit, s1, hM, d', next, sim', ↓reduceIte,
          ProbOracleComp.runWith_pure])
      (by simp [updateTrack, updateTrackRecvStep, hph, hsC, MidTrack.set_self_eq])
      fun τ => ?_
    rw [hRealPt τ, (hBYConst τ).1, (hBYConst τ).2]
    congr 1
    congr 1
    rw [hOpenEq next ideal rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) τ]
    dsimp only [auditStepReal]
    rw [hPh τ]
    congr 1
    congr 1
    have hDataEq : ∀ ph : SimRecvPhase,
        realRecvData C (cap κ) κ sender otId (s1.setRecv sender otId ph) ideal
        (track sender otId) (getSlotTape τ sender otId) d' (numRots κ) (numRots κ) false 0 =
        { realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0 with
          cSBits := Function.update d.cSBits idx cSVal } := fun ph => by
      dsimp only [d', realRecvData]
      congr 1
      funext r'
      by_cases hr' : r' < numRots κ <;> simp only [hr', ↓reduceIte]
      unfold effY
      simp only [hsC, ↓reduceIte]
      rfl
    simp only [hM, ↓reduceIte, realRecvPhase, hr,
      show (s1.setRecv sender otId next).simRecv sender otId = next by simp [ComOTSimState.setRecv]]
    by_cases hlt : idx + 1 < numPairs κ
    · simp only [hlt, show next = .auditStep d' (idx + 1) by simp [next, hlt], ↓reduceIte, hDataEq]
      rfl
    · simp only [hlt, show next = .stage1Init d' by simp [next, hlt], ↓reduceIte, hDataEq]
      rfl
  · have hMF : (yAud == (if bAud then a1Val else a0Val)) = false := Bool.eq_false_iff.mpr hM
    let sim' := s1.setRecv sender otId .aborted
    let ideal' := (ideal.stepBackdoor (.abortOT sender otId r)).2
    have hIdM := ideal_abortOT_meta ideal sender otId r
    refine recvStep_pure_pointwise (sim' := sim') (ideal' := ideal') (track' := track)
      (rOut := .ack)
      (by
        simp only [simComp, hAb1F, Bool.false_eq_true, ↓reduceIte]
        simp only [hDel1', hcs', ↓reduceIte, hAb2F', Bool.false_eq_true]
        simp only [hDel2a', hDel2b', Bool.and_self, ↓reduceIte, ha0', ha1', hsC,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
        simp only [bAud, yAud, cBit, hMF, Bool.false_eq_true, ↓reduceIte]
        exact runWith_recv_abort sender otId)
      (by simp [updateTrack, updateTrackRecvStep, hph, hsC, MidTrack.set_self_eq])
      fun τ => ?_
    rw [hRealPt τ, (hBYConst τ).1, (hBYConst τ).2]
    congr 1
    congr 1
    rw [hOpenEq .aborted ideal' hIdM.1 hIdM.2 τ]
    dsimp only [auditStepReal]
    rw [hPh τ]
    congr 1
    congr 1
    simp [hMF, realRecvPhase, hr, ComOTSimState.setRecv]

private theorem midKernel_recvStep_auditStep_open_honest {C : Finset (Fin 2)} {cap otCap : ℕ →
    ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .auditStep d idx)
    (hDel1 : (sim.simHCom.hcom.bank sender).openDelivered
      [cSSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2] = true)
    {cSVal : Bool}
    (hcs : (sim.simHCom.hcom.bank sender).opened
      [cSSlot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2] = some cSVal)
    (hDel2 : (sim.simHCom.hcom.bank sender).openDelivered
      [a0Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        true ∧
      (sim.simHCom.hcom.bank sender).openDelivered
      [a1Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        true)
    {a0Val a1Val : Bool}
    (ha0 : (sim.simHCom.hcom.bank sender).opened
      [a0Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        some a0Val)
    (ha1 : (sim.simHCom.hcom.bank sender).opened
      [a1Slot (cap κ) κ otId (decodePair κ idx).1 (decodePair κ idx).2 (cSVal ^^ d.cRBits idx)] =
        some a1Val)
    (hsC : sender ∉ C) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let lcs := [cSSlot (cap κ) κ otId j k]
    let sBank := sim.simHCom.hcom.bank sender
    let r := 1 - sender
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if !sBank.openDelivered lcs && sBank.aborted then do
        let _ ← queryNet (.inr (.abortOT sender otId r))
        return (.ack, sim.setRecv sender otId .aborted)
      else if sBank.openDelivered lcs then
        match sBank.opened lcs with
        | some cSVal =>
          let cBit := cSVal ^^ d.cRBits idx
          let la0 := [a0Slot (cap κ) κ otId j k cBit]
          let la1 := [a1Slot (cap κ) κ otId j k cBit]
          if (!sBank.openDelivered la0 && sBank.aborted) ||
              (!sBank.openDelivered la1 && sBank.aborted) then do
            let _ ← queryNet (.inr (.abortOT sender otId r))
            return (.ack, sim.setRecv sender otId .aborted)
          else if sBank.openDelivered la0 && sBank.openDelivered la1 then
            match sBank.opened la0, sBank.opened la1 with
            | some a0Val, some a1Val => do
              let (bAud, yAud) ← if sender ∈ C then
                  let b := d.audBBits idx
                  let st := (sim.simFOT sender ⟨otId, j, k, cBit⟩).getD {}
                  let y := match st.senderMsgs with | some msgs => msgs.select b | none => false
                  pure (b, y)
                else
                  (do
                    let b ← ProbOracleComp.sample unifBool
                    pure (b, if b then a1Val else a0Val))
              let s1 := (sim.openSlot r [bSlot (cap κ) κ otId j k cBit] bAud).openSlot
                r [ySlot (cap κ) κ otId j k cBit] yAud
              if yAud == (if bAud then a1Val else a0Val) then
                let d' : SimRecvData := { d with cSBits := Function.update d.cSBits idx cSVal }
                let next := if idx + 1 < numPairs κ then .auditStep d' (idx + 1) else .stage1Init d'
                return (.ack, s1.setRecv sender otId next)
              else do
                let _ ← queryNet (.inr (.abortOT sender otId r))
                return (.ack, s1.setRecv sender otId .aborted)
            | _, _ => return (.ack, sim)
          else return (.ack, sim)
        | none => return (.ack, sim)
      else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.recvStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro j k lcs sBank r simComp
  have hR0 := hInv.recvSlot sender hr otId hot
  obtain ⟨hidx, hdec, hPairEq0, hCoinAll, hDel0, hAb1F0, hAb2F0, hrIdxLt⟩ :=
    auditStep_open_meta hInv hr hot hph hDel1 hDel2
  have hPairEq : pairIdx κ j k = idx := hPairEq0
  have hAb1F : (!sBank.openDelivered lcs && sBank.aborted) = false := hAb1F0
  have hAb2F' : ((!sBank.openDelivered [a0Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] &&
      sBank.aborted) ||
      (!sBank.openDelivered [a1Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] &&
        sBank.aborted)) = false := hAb2F0
  have hT0 := hR0.trackDataMatch d (by simp [hph, SimRecvPhase.data?])
  let cBit := cSVal ^^ d.cRBits idx
  let rIdx := rotIdx κ j k cBit
  have hAud0 : (track sender otId).rAudited = idx := by simpa [hph] using hR0.rAuditedEq hsC
  have hS0 := hInv.senderSlot sender hsC otId hot
  obtain ⟨hIdxCoin, hcSEq⟩ := hS0.honestCSOpenDom idx hidx cSVal hcs
  have hCRSync : sim.simSentCoinR sender otId idx = some ((track sender otId).sCR idx) := by
    refine hS0.honestCRSync hr idx hidx ?_
    cases hphS : sim.simSender sender otId with
    | idle | rotSend _ _ | waitRecvRot _ _ | coinCommit _ _ | waitCoinR _ _ =>
      have h0 : (track sender otId).sOpenedCoin = 0 := by simpa [hphS] using hS0.sOpenedCoinEq
      omega
    | aborted => exact hIdxCoin
    | _ => simp [SimSenderPhase.stage]
  have hcREq : d.cRBits idx = (track sender otId).sCR idx := by
    have h1 := hT0.1 idx (hCoinAll ▸ hidx)
    rw [hCRSync, Option.some.injEq] at h1
    exact h1.symm
  have hcBitAud : cBit = ((track sender otId).sCS idx ^^ (track sender otId).sCR idx) := by
    dsimp only [cBit]
    rw [hcSEq, hcREq]
  obtain ⟨_, ⟨a0', ha0AB, ha0Op⟩, ⟨a1', ha1AB, ha1Op⟩⟩ := hS0.honestAudOpened hr idx hIdxCoin
  rw [← hcBitAud] at ha0AB ha0Op ha1AB ha1Op
  have ha0Eq : a0' = a0Val := by
    rw [show sBank.opened [a0Slot (cap κ) κ otId j k cBit] = some a0Val from ha0] at ha0Op
    exact Option.some.inj ha0Op.symm
  have ha1Eq : a1' = a1Val := by
    rw [show sBank.opened [a1Slot (cap κ) κ otId j k cBit] = some a1Val from ha1] at ha1Op
    exact Option.some.inj ha1Op.symm
  subst a0'
  subst a1'
  let L := lensB (oc := otCap κ) (κ := κ) sender ⟨otId, hot⟩ ⟨rIdx, hrIdxLt⟩
  have hBYReal : ∀ τ,
      effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId) rIdx = L.get τ ∧
      effY C (cap κ) κ sender otId sim ideal (track sender otId) (getSlotTape τ sender otId) rIdx =
        (if L.get τ then a1Val else a0Val) := by
    intro τ
    have hB : effB C κ sender otId ideal (track sender otId) (getSlotTape τ sender otId) rIdx =
        L.get τ := by
      have hrIdxLt' : rIdx < numRots κ := hrIdxLt
      unfold effB
      rw [decodeRot_rotIdx hdec.2 cBit]
      dsimp only
      simp only [hsC, ↓reduceIte, show idx % privRep κ = k from rfl, hPairEq, hAud0,
        lt_self_iff_false, decide_false, Bool.false_and, Bool.false_eq_true, hDel0, Nat.not_lt_zero,
        hrIdxLt', ↓reduceDIte, L, lensB, getSlotTape, hot]
    refine ⟨hB, ?_⟩
    unfold effY
    simp only [hsC, ↓reduceIte, hB]
    have hEffA : ∀ β, effA C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) rIdx β = if β then a1Val else a0Val := fun β => by
      change effA C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) (rotIdx κ j k cBit) β = if β then a1Val else a0Val
      unfold effA
      rw [decodeRot_rotIdx hdec.2 cBit]
      dsimp only
      have hNeS : (cBit == trSurv κ (track sender otId) j k) = false := by
        unfold trSurv
        rw [hPairEq, hcBitAud]
        cases ((track sender otId).sCS idx ^^ (track sender otId).sCR idx) <;> rfl
      rw [hNeS]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases β <;> simp [rawA, j, k, ha0AB, ha1AB]
    rw [hEffA]
  dsimp only [rIdx, j, k, cBit, decodePair] at hBYReal
  simp_rw [auditStep_open_realPt hInv hr hot hph hDel1 hcs hDel2 ha0 ha1,
    (hBYReal _).1, (hBYReal _).2]
  simp only [simComp, hAb1F, Bool.false_eq_true, ↓reduceIte]
  simp only [show sBank.openDelivered lcs = true from hDel1,
    show sBank.opened lcs = some cSVal from hcs, ↓reduceIte, hAb2F', Bool.false_eq_true]
  simp only [show sBank.openDelivered [a0Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] = true
      from hDel2.1,
    show sBank.openDelivered [a1Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] = true
      from hDel2.2,
    Bool.and_self, ↓reduceIte,
    show sBank.opened [a0Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] = some a0Val from ha0,
    show sBank.opened [a1Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] = some a1Val from ha1,
    hsC]
  rw [ProbOracleComp.runWith_bind]
  simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
    PMF.bind_bind, PMF.pure_bind, beq_self_eq_true, ↓reduceIte]
  erw [PMF.bind_pure_comp]
  rw [L.uniform_bind_of_set (H := fun bAud τ =>
    ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
      packReal cap otCap κ C (auditStepReal (cap κ) κ sender otId idx cSVal d a0Val a1Val bAud
        (if bAud then a1Val else a0Val) (realOf C (cap κ) (otCap κ) κ sim ideal track τ))))]
  refine congrArg (unifBool.eval.bind ·) (funext fun bAud =>
    congrArg (PMF.map · _) (funext fun τ =>
      congrArg (fun s => ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C s)) ?_))
  let yAud := if bAud then a1Val else a0Val
  let s1 := (sim.openSlot r [bSlot (cap κ) κ otId j k cBit] bAud).openSlot
    r [ySlot (cap κ) κ otId j k cBit] yAud
  let d' : SimRecvData := { d with cSBits := Function.update d.cSBits idx cSVal }
  let next := if idx + 1 < numPairs κ then SimRecvPhase.auditStep d' (idx + 1) else .stage1Init d'
  let sim' := s1.setRecv sender otId next
  let track' := updateTrack C (cap κ) (otCap κ) κ
    (.inr (.outer (.recvStep sender otId))) sim sim' track
  have hTrEq : track' = track.set sender otId
      { track sender otId with
        rAudited := idx + 1
        rAudSide := Function.update (track sender otId).rAudSide idx cBit
        rAudB := Function.update (track sender otId).rAudB idx bAud } := by
    have hcs' : (sim.simHCom.hcom.bank sender).opened
        [cSSlot (cap κ) κ otId (idx / privRep κ) (idx % privRep κ)] = some cSVal := hcs
    simp only [track', updateTrack, hr, not_false_eq_true, hot, and_self, ↓reduceIte,
      updateTrackRecvStep, hph, hsC, sim', ComOTSimState.setRecv, Function.update_self,
      next, hcs', Option.getD_some]
    split_ifs <;> simp [s1, ComOTSimState.openSlot, ComOTSimState.setBank, r, cBit, j, k]
  have hEffB_self : ∀ r',
      effB C κ sender otId ideal (track' sender otId) (getSlotTape τ sender otId) r' =
        effB C κ sender otId ideal (track sender otId)
          (getSlotTape (L.set τ bAud) sender otId) r' := fun r' => by
    rw [hTrEq]
    simp only [MidTrack.set, Function.update_self]
    exact effB_lensB_flip_eq hot hidx cBit bAud τ r' (by simp [hsC, hAud0]) (by simp [hsC])
      hDel0 hDel0 rfl rfl
  have hTP := lensB_tape_props (sender := sender) (ot := ⟨otId, hot⟩) (r₁ := ⟨rIdx, hrIdxLt⟩)
    (v := bAud) τ
  have hFrame := realOf_recv_preWire_frame hInv hr (by simp [hph]) (by simp [hph, recvWireLim])
    (sim' := sim') (track' := track') rfl rfl rfl rfl
    (fun s' ot' hne => setRecv_ne s1 sender s' otId ot' next hne)
    (fun q hq => by simp [sim', s1, r, ComOTSimState.setRecv, ComOTSimState.openSlot,
      ComOTSimState.setBank, Function.update_of_ne hq])
    (by simp [sim', s1, r, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank])
    (fun s' ot' hne => by
      rw [hTrEq]
      exact MidTrack.set_ne track sender s' otId ot' _ hne)
    (by
      rw [hTrEq]
      simp [MidTrack.set])
    (by
      rw [hTrEq]
      simp [MidTrack.set])
    τ (L.set τ bAud) hEffB_self hTP.1 hTP.2
  change auditStepReal (cap κ) κ sender otId idx cSVal d a0Val a1Val bAud yAud
      (realOf C (cap κ) (otCap κ) κ sim ideal track (L.set τ bAud)) =
    realOf C (cap κ) (otCap κ) κ sim' ideal track' τ
  rw [hFrame, auditStep_open_bank_eq (track := track) hr otId j k cBit bAud yAud next
    (L.set τ bAud)]
  have hY_self : ∀ r', effY C (cap κ) κ sender otId sim' ideal (track' sender otId)
      (getSlotTape τ sender otId) r' =
      effY C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape (L.set τ bAud) sender otId) r' := fun r' => by
    unfold effY
    dsimp only
    rw [hEffB_self r', hTrEq]
    simp only [hsC, ↓reduceIte, MidTrack.set, Function.update_self]
    exact effA_congr_fields (sim₁ := sim') (sim₂ := sim) rfl
      (by simp [sim', s1, r, ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hTP.2.1 r' _
  have hDataEq : realRecvData C (cap κ) κ sender otId sim' ideal (track' sender otId)
      (getSlotTape τ sender otId) d' (numRots κ) (numRots κ) false 0 =
      { realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape (L.set τ bAud) sender otId) d (numRots κ) (numRots κ) false 0 with
        cSBits := Function.update d.cSBits idx cSVal } := by
    dsimp -zeta only [d']
    unfold realRecvData
    dsimp -zeta only
    congr 1
    · exact funext fun r' => by simp [hEffB_self r']
    · exact funext fun r' => by simp [hY_self r']
  dsimp -zeta only [auditStepReal]
  simp only [realOf, realRecvPhase, hr, hph, ↓reduceIte,
    show (yAud == (if bAud then a1Val else a0Val)) = true from beq_self_eq_true _]
  rw [RealFlatState.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  dsimp only [ComOTHybridState.setRecv]
  congr 1
  congr 1
  congr 1
  simp only [show sim'.simRecv sender otId = next by simp [sim', ComOTSimState.setRecv], next]
  by_cases hlt : idx + 1 < numPairs κ
  · simp only [hlt, ↓reduceIte]
    exact congrArg (RecvOTPhase.auditStep · (idx + 1)) hDataEq.symm
  · simp only [hlt, ↓reduceIte]
    exact congrArg RecvOTPhase.stage1Init hDataEq.symm


private theorem midKernel_recvStep_auditStep {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hr : (1 - sender) ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .auditStep d idx) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let lcs := [cSSlot (cap κ) κ otId j k]
    let sBank := sim.simHCom.hcom.bank sender
    let r := 1 - sender
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if !sBank.openDelivered lcs && sBank.aborted then do
        let _ ← queryNet (.inr (.abortOT sender otId r))
        return (.ack, sim.setRecv sender otId .aborted)
      else if sBank.openDelivered lcs then
        match sBank.opened lcs with
        | some cSVal =>
          let cBit := cSVal ^^ d.cRBits idx
          let la0 := [a0Slot (cap κ) κ otId j k cBit]
          let la1 := [a1Slot (cap κ) κ otId j k cBit]
          if (!sBank.openDelivered la0 && sBank.aborted) ||
              (!sBank.openDelivered la1 && sBank.aborted) then do
            let _ ← queryNet (.inr (.abortOT sender otId r))
            return (.ack, sim.setRecv sender otId .aborted)
          else if sBank.openDelivered la0 && sBank.openDelivered la1 then
            match sBank.opened la0, sBank.opened la1 with
            | some a0Val, some a1Val => do
              let (bAud, yAud) ← if sender ∈ C then
                  let b := d.audBBits idx
                  let st := (sim.simFOT sender ⟨otId, j, k, cBit⟩).getD {}
                  let y := match st.senderMsgs with | some msgs => msgs.select b | none => false
                  pure (b, y)
                else
                  (do
                    let b ← ProbOracleComp.sample unifBool
                    pure (b, if b then a1Val else a0Val))
              let s1 := (sim.openSlot r [bSlot (cap κ) κ otId j k cBit] bAud).openSlot
                r [ySlot (cap κ) κ otId j k cBit] yAud
              if yAud == (if bAud then a1Val else a0Val) then
                let d' : SimRecvData := { d with cSBits := Function.update d.cSBits idx cSVal }
                let next := if idx + 1 < numPairs κ then .auditStep d' (idx + 1) else .stage1Init d'
                return (.ack, s1.setRecv sender otId next)
              else do
                let _ ← queryNet (.inr (.abortOT sender otId r))
                return (.ack, s1.setRecv sender otId .aborted)
            | _, _ => return (.ack, sim)
          else return (.ack, sim)
        | none => return (.ack, sim)
      else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleRecvStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((rOut, hyb'), (hcom', fot')) =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((rOut, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.recvStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro j k lcs sBank r simComp
  have hLcsNU : lcs.all (· < cap κ) = false := by simp [lcs, cSSlot, otBase]; omega
  have hD_j : idx / privRep κ = j := rfl
  have hD_k : idx % privRep κ = k := rfl
  have hQOp : ∀ (l : List ℕ), l.all (· < cap κ) = false → ∀ τ,
      (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput (1 - sender)
          (.queryOpen l) =
        (if sBank.openDelivered l then (sBank.opened l).map (HComAndOutput.openedLin l)
          else if sBank.aborted then some .aborted else none,
         (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) :=
    fun l hNU τ =>
      recv_queryOpen_nonUser (C := C) (cap := cap) (otCap := otCap) (κ := κ) (sim := sim)
        (ideal := ideal) (track := track) (sender := sender) hNU τ
  have hPhOf : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.recvPhase sender otId =
      .auditStep (realRecvData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0) idx := fun τ => by
    simp [realOf, realRecvPhase, hr, hph]
  have hTrNoop : ∀ s',
      (s'.simRecv sender otId = .aborted ∨ s'.simRecv sender otId = .auditStep d idx) →
      updateTrack C (cap κ) (otCap κ) κ (.inr (.outer (.recvStep sender otId))) sim s' track =
        track := fun s' h => by
    rcases h with hA | hS
    · simp [updateTrack, updateTrackRecvStep, hph, hA, MidTrack.set_self_eq]
    · simp [updateTrack, updateTrackRecvStep, hph, hS, MidTrack.set_self_eq]
  have hrdCR : ∀ (τ : FullTape (otCap κ) κ), (realRecvData C (cap κ) κ sender otId sim ideal
      (track sender otId) (getSlotTape τ sender otId) d (numRots κ) (numRots κ) false 0).cRBits
        idx =
      d.cRBits idx :=
    fun _ => rfl
  by_cases hAb1 : (!sBank.openDelivered lcs && sBank.aborted) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAb1
    refine recvStep_pure_pointwise (sim' := sim.setRecv sender otId .aborted) (rOut := .ack)
      (by simp only [simComp, hAb1.1, hAb1.2, Bool.not_false, Bool.and_self, ↓reduceIte]
          exact runWith_recv_abort sender otId)
      (hTrNoop _ (Or.inl (by simp [ComOTSimState.setRecv]))) fun τ => by
      simp only [handleRecvStep, hPhOf τ, hD_j, hD_k, ProbOracleComp.runWith_bind,
        realSubOracle_qHCom hr]
      rw [hQOp lcs hLcsNU τ]
      simp only [hAb1.1, hAb1.2, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
        ProbOracleComp.runWith_pure, PMF.pure_map, realOf_recv_abort hr otId τ]
  · have hAb1F : (!sBank.openDelivered lcs && sBank.aborted) = false := Bool.eq_false_iff.mpr hAb1
    by_cases hDel1 : sBank.openDelivered lcs = true
    · cases hcs : sBank.opened lcs with
      | none =>
        refine recvStep_pure_pointwise (sim' := sim) (ideal' := ideal) (rOut := .ack)
          (by simp only [simComp, hAb1F, Bool.false_eq_true, ↓reduceIte]
              simp only [hDel1, hcs, ↓reduceIte, ProbOracleComp.runWith_pure])
          (hTrNoop _ (Or.inr hph)) fun τ => by
          simp only [handleRecvStep, hPhOf τ, hD_j, hD_k, ProbOracleComp.runWith_bind,
            realSubOracle_qHCom hr]
          rw [hQOp lcs hLcsNU τ]
          simp only [hDel1, hcs, ↓reduceIte, Option.map_none, PMF.pure_bind,
            ProbOracleComp.runWith_pure, PMF.pure_map]
      | some cSVal =>
        let cBit := cSVal ^^ d.cRBits idx
        let la0 := [a0Slot (cap κ) κ otId j k cBit]
        let la1 := [a1Slot (cap κ) κ otId j k cBit]
        have hLa0NU : la0.all (· < cap κ) = false := by simp [la0, a0Slot, otBase]; omega
        have hLa1NU : la1.all (· < cap κ) = false := by simp [la1, a1Slot, otBase]; omega
        have hAb2Eq : ((if sBank.openDelivered la0 then (sBank.opened la0).map
              (HComAndOutput.openedLin la0)
                else if sBank.aborted then some .aborted else none) == some .aborted ||
              (if sBank.openDelivered la1 then (sBank.opened la1).map (HComAndOutput.openedLin la1)
                else if sBank.aborted then some .aborted else none) == some .aborted) =
            ((!sBank.openDelivered la0 && sBank.aborted) ||
              (!sBank.openDelivered la1 && sBank.aborted)) := by
          cases sBank.openDelivered la0 <;> cases sBank.openDelivered la1 <;>
            cases sBank.aborted <;> simp [openedLin_beq_aborted_false]
        cases hAb2 : ((!sBank.openDelivered la0 && sBank.aborted) ||
            (!sBank.openDelivered la1 && sBank.aborted)) with
        | true =>
          have hAb2' : ((!sBank.openDelivered [a0Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] &&
              sBank.aborted) ||
              (!sBank.openDelivered [a1Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] &&
                sBank.aborted)) = true := hAb2
          refine recvStep_pure_pointwise (sim' := sim.setRecv sender otId .aborted) (rOut := .ack)
            (by simp only [simComp, hAb1F, Bool.false_eq_true, ↓reduceIte]
                simp only [hDel1, hcs, ↓reduceIte, hAb2']
                exact runWith_recv_abort sender otId)
            (hTrNoop _ (Or.inl (by simp [ComOTSimState.setRecv]))) fun τ => by
            simp only [handleRecvStep, hPhOf τ, hD_j, hD_k, hrdCR,
              ProbOracleComp.runWith_bind, realSubOracle_qHCom hr]
            rw [hQOp lcs hLcsNU τ]
            simp only [hDel1, hcs, Option.map_some, ↓reduceIte, PMF.pure_bind,
              ProbOracleComp.runWith_bind, realSubOracle_qHCom hr]
            rw [hQOp la0 hLa0NU τ, hQOp la1 hLa1NU τ]
            simp only [hAb2Eq.trans hAb2, ↓reduceIte, ProbOracleComp.runWith_pure,
              PMF.pure_map, realOf_recv_abort hr otId τ]
        | false =>
          have hAb2F' : ((!sBank.openDelivered [a0Slot (cap κ) κ otId j k (cSVal ^^
              d.cRBits idx)] && sBank.aborted) ||
              (!sBank.openDelivered [a1Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] &&
                sBank.aborted)) = false := hAb2
          have hAb2RF := hAb2Eq.trans hAb2
          have hWaitReal : ∀ τ, (sBank.openDelivered la0 = true → sBank.openDelivered la1 = true →
              sBank.opened la0 = none ∨ sBank.opened la1 = none) →
              (ProbOracleComp.runWith (realSubOracle C)
                (handleRecvStep (cap κ) κ sender otId
                  (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb)
                ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom,
                 (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot)).map
                (fun ((rOut, hyb'), (hcom', fot')) =>
                  ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
                    packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
              PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
                packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim ideal track τ)) := by
            intro τ hNone
            simp only [handleRecvStep, hPhOf τ, hD_j, hD_k, hrdCR,
              ProbOracleComp.runWith_bind, realSubOracle_qHCom hr]
            rw [hQOp lcs hLcsNU τ]
            simp only [hDel1, hcs, Option.map_some, ↓reduceIte, PMF.pure_bind,
              ProbOracleComp.runWith_bind, realSubOracle_qHCom hr]
            rw [hQOp la0 hLa0NU τ, hQOp la1 hLa1NU τ]
            simp only [hAb2RF, Bool.false_eq_true, ↓reduceIte]
            cases hd0 : sBank.openDelivered la0 <;> cases hd1 : sBank.openDelivered la1
            · cases hAbS : sBank.aborted <;> simp_all [ProbOracleComp.runWith_pure]
            · cases hAbS : sBank.aborted <;> simp_all [ProbOracleComp.runWith_pure]
            · cases hAbS : sBank.aborted <;> simp_all [ProbOracleComp.runWith_pure]
            · rcases hNone hd0 hd1 with h0 | h1
              · simp [h0, ProbOracleComp.runWith_pure]
              · cases sBank.opened la0 <;> simp [h1, ProbOracleComp.runWith_pure]
          by_cases hDel2 : (sBank.openDelivered la0 && sBank.openDelivered la1) = true
          · simp only [Bool.and_eq_true] at hDel2
            have hDel2a : sBank.openDelivered [a0Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] =
                true := hDel2.1
            have hDel2b : sBank.openDelivered [a1Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] =
                true := hDel2.2
            cases ha0 : sBank.opened [a0Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] with
            | none =>
              refine recvStep_pure_pointwise (sim' := sim) (ideal' := ideal) (rOut := .ack)
                (by simp only [simComp, hAb1F, Bool.false_eq_true, ↓reduceIte]
                    simp only [hDel1, hcs, ↓reduceIte, hAb2F', Bool.false_eq_true]
                    simp only [hDel2a, hDel2b, Bool.and_self, ↓reduceIte, ha0,
                      ProbOracleComp.runWith_pure])
                (hTrNoop _ (Or.inr hph)) fun τ => hWaitReal τ fun _ _ => Or.inl ha0
            | some a0Val =>
              cases ha1 : sBank.opened [a1Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)] with
              | none =>
                refine recvStep_pure_pointwise (sim' := sim) (ideal' := ideal) (rOut := .ack)
                  (by simp only [simComp, hAb1F, Bool.false_eq_true, ↓reduceIte]
                      simp only [hDel1, hcs, ↓reduceIte, hAb2F', Bool.false_eq_true]
                      simp only [hDel2a, hDel2b, Bool.and_self, ↓reduceIte, ha0, ha1,
                        ProbOracleComp.runWith_pure])
                  (hTrNoop _ (Or.inr hph)) fun τ => hWaitReal τ fun _ _ => Or.inr ha1
              | some a1Val =>
                by_cases hsC : sender ∈ C
                · exact midKernel_recvStep_auditStep_open_corrupt hInv hr hot hph hDel1 hcs hDel2
                    ha0 ha1 hsC
                · exact midKernel_recvStep_auditStep_open_honest hInv hr hot hph hDel1 hcs hDel2 ha0
                    ha1 hsC
          · have hDel2F : (sBank.openDelivered la0 && sBank.openDelivered la1) = false :=
              Bool.eq_false_iff.mpr hDel2
            have hDel2F' : (sBank.openDelivered [a0Slot (cap κ) κ otId j k (cSVal ^^
                d.cRBits idx)] &&
                sBank.openDelivered [a1Slot (cap κ) κ otId j k (cSVal ^^ d.cRBits idx)]) = false :=
                  hDel2F
            refine recvStep_pure_pointwise (sim' := sim) (ideal' := ideal) (rOut := .ack)
              (by simp only [simComp, hAb1F, Bool.false_eq_true, ↓reduceIte]
                  simp only [hDel1, hcs, ↓reduceIte, hAb2F', hDel2F',
                    Bool.false_eq_true, ProbOracleComp.runWith_pure])
              (hTrNoop _ (Or.inr hph)) fun τ =>
              hWaitReal τ fun h0 h1 => by simp [h0, h1] at hDel2F
    · have hDel1F : sBank.openDelivered lcs = false := Bool.eq_false_iff.mpr hDel1
      have hAbS : sBank.aborted = false := by cases h : sBank.aborted <;> simp_all
      refine recvStep_pure_pointwise (sim' := sim) (ideal' := ideal) (rOut := .ack)
        (by simp only [simComp, hAb1F, Bool.false_eq_true, ↓reduceIte]
            simp only [hDel1F, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure])
        (hTrNoop _ (Or.inr hph)) fun τ => by
        simp only [handleRecvStep, hPhOf τ, hD_j, hD_k, ProbOracleComp.runWith_bind,
          realSubOracle_qHCom hr]
        rw [hQOp lcs hLcsNU τ]
        simp only [hDel1F, hAbS, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
          ProbOracleComp.runWith_pure, PMF.pure_map]

end Cslib.Crypto.Protocols.UC
