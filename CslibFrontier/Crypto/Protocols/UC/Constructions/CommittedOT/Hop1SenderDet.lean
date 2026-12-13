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

/-!
# Hop 1 (`comOTProtocol` ↔ `midMachine`): Deterministic Sender Phases & `deliverCoinR`

Proves exact `0`-error single-step `midKernel` intertwining for all deterministic `senderStep`
phases (`waitRecvRot`, `auditVerify`, `waitDelta`, `verifyZ`, `verifyCirc`, `waitFinal`, and
no-op phases) as well as `deliverCoinR`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Shared pure-transition wrapper for deterministic sender steps -/

private theorem senderStep_pure_pointwise {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim sim' : ComOTSimState} {ideal ideal' : ComOTState} {track track' : MidTrack}
    {sender : Fin 2} {otId : ℕ} {simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR ×
      ComOTSimState)}
    (hRun : ProbOracleComp.runWith (idealPureOracle C) simComp ideal =
      PMF.pure ((.ack, sim'), ideal'))
    (hTr : updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim sim' track = track')
    (hReal : ∀ τ : FullTape (otCap κ) κ,
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId
            (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb)
          ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom,
           (realOf C (cap κ) (otCap κ) κ sim ideal track τ).fot)).map
        (fun ((r, hyb'), (hcom', fot')) =>
          ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ sim' ideal' track' τ))) :
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((r, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  rw [hRun, PMF.pure_bind]; dsimp only; rw [hTr, ← PMF.bind_pure_comp, Function.comp_def]
  congr 1; funext τ; exact hReal τ

private theorem check2_aborted_eq {d1 d2 ab : Bool} {x1 x2 : Option HComAndOutput}
    (hx1 : (x1 == some .aborted) = false) (hx2 : (x2 == some .aborted) = false) :
    ((if d1 then x1 else if ab then some .aborted else none) == some .aborted ||
     (if d2 then x2 else if ab then some .aborted else none) == some .aborted) =
    ((!d1 && ab) || (!d2 && ab)) := by
  cases d1 <;> cases d2 <;> cases ab <;> simp [hx1, hx2]

/-- Shared `realOf` phase-update equation before alignment (`sOpenedAlign = 1`, `sOpenedE = false`)
used by both `midKernel_senderStep_waitDelta` and `midKernel_step_deliverCoinR`. -/
private theorem realOf_sender_beforeAlign_step {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack} {sender : Fin 2}
    {otId : ℕ} (next : SimSenderPhase) (tr1 : SlotTrack)
    (hAl1 : (track sender otId).sOpenedAlign = 1) (hEF : (track sender otId).sOpenedE = false)
    (hTr1 : tr1.sOpenedAlign = 1 ∧ tr1.sOpenedE = false ∧
      tr1.sOpenedCoin = (track sender otId).sOpenedCoin ∧ tr1.sCS = (track sender otId).sCS ∧
      tr1.rCoinSent = (track sender otId).rCoinSent ∧
      tr1.rAudited = (track sender otId).rAudited ∧
      tr1.rOpenedDelta = (track sender otId).rOpenedDelta ∧
      tr1.rOpenedD = (track sender otId).rOpenedD ∧
      tr1.rAudSide = (track sender otId).rAudSide ∧ tr1.rAudB = (track sender otId).rAudB ∧
      tr1.rDelta = (track sender otId).rDelta ∧
      tr1.rAlign0 = (track sender otId).rAlign0 ∧ tr1.rAlign1 = (track sender otId).rAlign1 ∧
      tr1.rDBit = (track sender otId).rDBit)
    (τ : FullTape (otCap κ) κ)
    (nextRealPh : SenderOTPhase)
    (hPh : realSenderPhase C (cap κ) κ sender otId (sim.setSender sender otId next) ideal
        ((track.set sender otId tr1) sender otId) (getSlotTape τ sender otId) = nextRealPh) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    { real with hyb := real.hyb.setSender sender otId nextRealPh } =
      realOf C (cap κ) (otCap κ) κ (sim.setSender sender otId next) ideal
        (track.set sender otId tr1) τ := by
  let track' := track.set sender otId tr1
  have hEffA : ∀ (τ' : FullTape (otCap κ) κ) r b,
      effA C (cap κ) κ sender otId (sim.setSender sender otId next) ideal (track' sender otId)
          (getSlotTape τ' sender otId) r b =
        effA C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ' sender otId) r b := fun τ' r b => by
    rw [effA_eq_rawA_of_before_align (by simp [track', MidTrack.set, hTr1.1])
          (by simp [track', MidTrack.set, hTr1.2.1]),
        effA_eq_rawA_of_before_align (by omega) hEF]; rfl
  have hEffCS : ∀ (τ' : FullTape (otCap κ) κ) pIdx,
      effCS κ (track' sender otId) (getSlotTape τ' sender otId) pIdx =
        effCS κ (track sender otId) (getSlotTape τ' sender otId) pIdx := fun τ' pIdx => by
    simp [track', MidTrack.set, effCS, hTr1.2.2.1, hTr1.2.2.2.1]
  have hPhEq := realOf_sender_phase_only (C := C) (cap := cap) (otCap := otCap) (κ := κ)
    (sim := sim) (ideal := ideal) (ideal' := ideal) (track := track) (track' := track')
    (sender := sender) (otId := otId) next rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun s' ot' hne => MidTrack.set_ne track sender s' otId ot' tr1 hne)
    (by simp [track', MidTrack.set, hTr1.2.2.2.2]) hEffA hEffCS τ
  dsimp only [track'] at hPhEq
  rw [← hPh]; exact hPhEq.symm

private theorem realSenderData_congr_beforeAlign {C : Finset (Fin 2)} {c κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {tr tr' : SlotTrack} {st : SlotTape κ}
    {d d' : SimSenderData} {next : SimSenderPhase}
    (hAl : tr.sOpenedAlign = 1) (hE : tr.sOpenedE = false)
    (hAl' : tr'.sOpenedAlign = 1) (hE' : tr'.sOpenedE = false)
    (hCoin : tr'.sOpenedCoin = tr.sOpenedCoin) (hCS : tr'.sCS = tr.sCS)
    (hStatic : d'.slot0 = d.slot0 ∧ d'.slot1 = d.slot1 ∧ d'.slotOut = d.slotOut ∧
      d'.cSBits = d.cSBits ∧ d'.align0 = d.align0 ∧ d'.align1 = d.align1) :
    realSenderData C c κ sender otId (sim.setSender sender otId next) ideal tr' st d'
        (numRots κ) (numPairs κ) =
      { realSenderData C c κ sender otId sim ideal tr st d (numRots κ) (numPairs κ) with
        cRBits := d'.cRBits, deltaBits := d'.deltaBits } := by
  unfold realSenderData
  have hA : ∀ r b, effA C c κ sender otId (sim.setSender sender otId next) ideal tr' st r b =
      effA C c κ sender otId sim ideal tr st r b := fun r b => by
    rw [effA_eq_rawA_of_before_align (by omega) hE',
      effA_eq_rawA_of_before_align (by omega) hE]; rfl
  have hC : ∀ p, effCS κ tr' st p = effCS κ tr st p := fun p => by simp [effCS, hCoin, hCS]
  simp only [hStatic.1, hStatic.2.1, hStatic.2.2.1, hStatic.2.2.2.2.1, hStatic.2.2.2.2.2]
  congr 1
  · funext r; split_ifs <;> [exact hA r false; rfl]
  · funext r; split_ifs <;> [exact hA r true; rfl]
  · funext p; split_ifs <;> [exact hC p; rfl]

/-- `abortOT` preserves `hcomAnd` and every OT slot's submissions and recorded output bit. -/
theorem ideal_abortOT_meta (ideal : ComOTState) (sender : Fin 2) (otId : ℕ) (p : Fin 2) :
    let ideal' := (ideal.stepBackdoor (.abortOT sender otId p)).2
    ideal'.hcomAnd = ideal.hcomAnd ∧
    ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub ∧
      (ideal'.otSlots s ot).recvSub = (ideal.otSlots s ot).recvSub ∧
      (ideal'.otSlots s ot).outputBit = (ideal.otSlots s ot).outputBit := by
  dsimp only [ComOTState.stepBackdoor]
  split_ifs
  · exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨rfl, fun s ot => ?_⟩
    by_cases h : s = sender ∧ ot = otId
    · rcases h with ⟨rfl, rfl⟩; simp [ComOTState.setOT]
    · rw [setOT_ne ideal sender s otId ot _ (not_and_or.mp h)]; exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨rfl, fun s ot => ?_⟩
    by_cases h : s = sender ∧ ot = otId
    · rcases h with ⟨rfl, rfl⟩; simp [ComOTState.setOT]
    · rw [setOT_ne ideal sender s otId ot _ (not_and_or.mp h)]; exact ⟨rfl, rfl, rfl⟩

private theorem ideal_deliverSendOT_meta (ideal : ComOTState) (sender : Fin 2) (otId : ℕ) :
    let ideal' := (ideal.stepBackdoor (.deliverSendOT sender otId)).2
    ideal'.hcomAnd = ideal.hcomAnd ∧
    ∀ s ot, (ideal'.otSlots s ot).senderSub = (ideal.otSlots s ot).senderSub ∧
      (ideal'.otSlots s ot).recvSub = (ideal.otSlots s ot).recvSub ∧
      (ideal'.otSlots s ot).outputBit = (ideal.otSlots s ot).outputBit := by
  dsimp only [ComOTState.stepBackdoor]
  split_ifs
  · cases h1 : (ideal.otSlots sender otId).senderSub <;>
      cases h2 : (ideal.otSlots sender otId).recvSub <;>
      cases h3 : (ideal.otSlots sender otId).outputBit
    all_goals try exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    dsimp only; split_ifs
    · refine ⟨rfl, fun s ot => ?_⟩
      by_cases h : s = sender ∧ ot = otId
      · rcases h with ⟨rfl, rfl⟩; simp [ComOTState.setOT, h1, h2, h3]
      · rw [setOT_ne ideal sender s otId ot _ (not_and_or.mp h)]; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem realOf_sender_abort {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} (hs : sender ∉ C) (otId : ℕ) (τ : FullTape (otCap κ) κ) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let ideal' := (ideal.stepBackdoor (.abortOT sender otId sender)).2
    realOf C (cap κ) (otCap κ) κ (sim.setSender sender otId .aborted) ideal' track τ =
      { real with hyb := real.hyb.setSender sender otId .aborted } := by
  intro real ideal'
  have hM := ideal_abortOT_meta ideal sender otId sender
  have h := realOf_sender_phase_only (C := C) (cap := cap) (otCap := otCap) (κ := κ)
    (sim := sim) (ideal := ideal) (ideal' := ideal') (track := track) (track' := track)
    (sender := sender) (otId := otId) .aborted hM.1 hM.2 (fun _ _ _ => rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun _ r b => effA_congr rfl (fun _ => rfl)
      (fun _ br => by unfold targetE; rw [hM.1, (hM.2 sender otId).1]) rfl r b)
    (fun _ _ => rfl) τ
  simpa [realSenderPhase, hs, ComOTSimState.setSender] using h

private theorem realOf_sender_sameTrack {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} {otId : ℕ} (nextPh : SimSenderPhase) (τ : FullTape (otCap κ) κ) :
    let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
    let newPh := realSenderPhase C (cap κ) κ sender otId (sim.setSender sender otId nextPh)
      ideal (track sender otId) (getSlotTape τ sender otId)
    realOf C (cap κ) (otCap κ) κ (sim.setSender sender otId nextPh) ideal track τ =
      { real with hyb := real.hyb.setSender sender otId newPh } :=
  realOf_sender_phase_only (sender := sender) (otId := otId) nextPh rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun _ _ _ => rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun _ _ _ => rfl) (fun _ _ => rfl) τ

private theorem runWith_sender_abort {C : Finset (Fin 2)} {sim : ComOTSimState}
    {ideal : ComOTState} (sender : Fin 2) (otId : ℕ) :
    ProbOracleComp.runWith (idealPureOracle C) (do
      let _ ← queryNet (.inr (.abortOT sender otId sender))
      return (ComOTNetR.ack, sim.setSender sender otId .aborted)) ideal =
      PMF.pure ((.ack, sim.setSender sender otId .aborted),
        (ideal.stepBackdoor (.abortOT sender otId sender)).2) := by
  rw [ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
  simp [idealPureOracle, routedPure_inr, ProbOracleComp.runWith_pure]

/-- Shared two-query (`queryCommit` + `queryOpen`) check-and-abort dispatcher for
`midKernel_senderStep_verifyZ` and `midKernel_senderStep_waitFinal`. -/
private theorem senderStep_checkComOpen {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {sender : Fin 2} (hs : sender ∉ C) {otId sz : ℕ} {lz : List ℕ} {expected : Bool}
    {nextPh : FullTape (otCap κ) κ → SenderOTPhase}
    {simMatch : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState)}
    (hLzNU : lz.all (· < cap κ) = false)
    (hTr : ∀ s', updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.senderStep sender otId))) sim s' track = track)
    (hStep : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      handleSenderStep (cap κ) κ sender otId real.hyb = do
        let oz ← qHCom sender (.queryCommit sz)
        let oc ← qHCom sender (.queryOpen lz)
        if oz == some .aborted || oc == some .aborted then
          return (.ack, real.hyb.setSender sender otId .aborted)
        else match oz, oc with
          | some (.committed _), some (.openedLin _ v) =>
            if v == expected then
              return (.ack, real.hyb.setSender sender otId (nextPh τ))
            else return (.ack, real.hyb.setSender sender otId .aborted)
          | _, _ => return (.ack, real.hyb))
    (hMatch : (sim.simHCom.hcom.bank (1 - sender)).comDelivered sz = true →
      (sim.simHCom.hcom.bank (1 - sender)).openDelivered lz = true →
      (sim.simHCom.hcom.bank (1 - sender)).opened lz = some expected →
      ∃ sim' ideal',
        ProbOracleComp.runWith (idealPureOracle C) simMatch ideal =
          PMF.pure ((.ack, sim'), ideal') ∧
        ∀ τ,
          let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
          { real with hyb := real.hyb.setSender sender otId (nextPh τ) } =
            realOf C (cap κ) (otCap κ) κ sim' ideal' track τ) :
    let rBank := sim.simHCom.hcom.bank (1 - sender)
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if (!rBank.comDelivered sz && rBank.aborted) ||
          (!rBank.openDelivered lz && rBank.aborted) then do
        let _ ← queryNet (.inr (.abortOT sender otId sender))
        return (.ack, sim.setSender sender otId .aborted)
      else if rBank.comDelivered sz && rBank.openDelivered lz then
        match rBank.opened lz with
        | some v => if v == expected then simMatch else do
            let _ ← queryNet (.inr (.abortOT sender otId sender))
            return (.ack, sim.setSender sender otId .aborted)
        | none => return (.ack, sim)
      else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((r, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro rBank simComp
  have hRealRun : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let oz := if rBank.comDelivered sz then some (HComAndOutput.committed sz)
        else if rBank.aborted then some .aborted else none
      let oc := if rBank.openDelivered lz then (rBank.opened lz).map (HComAndOutput.openedLin lz)
        else if rBank.aborted then some .aborted else none
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb) (real.hcom, real.fot)).map
        (fun ((r, hyb'), (hcom', fot')) =>
          ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
            packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C (if oz == some .aborted || oc == some .aborted then
            { real with hyb := real.hyb.setSender sender otId .aborted }
          else match oz, oc with
          | some (.committed _), some (.openedLin _ v) =>
            if v == expected then { real with hyb := real.hyb.setSender sender otId (nextPh τ) }
            else { real with hyb := real.hyb.setSender sender otId .aborted }
          | _, _ => real)) := by
    intro τ real oz oc
    have hQ := realBank_sender_query_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
      (sim := sim) (ideal := ideal) (track := track) (sender := sender) τ
    have hStepZ : real.hcom.stepInput sender (.queryCommit sz) = (oz, real.hcom) := by
      dsimp only [real]
      simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
        hQ.1, hQ.2.2.1]; dsimp only [oz]; split_ifs <;> rfl
    have hStepC : real.hcom.stepInput sender (.queryOpen lz) = (oc, real.hcom) := by
      dsimp only [real]
      simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
        hQ.2.1, hQ.2.2.1, hQ.2.2.2.1 lz hLzNU]
      dsimp only [oc]; split_ifs <;> try rfl
      cases rBank.opened lz <;> rfl
    rw [hStep τ]
    simp only [ProbOracleComp.runWith_bind, realSubOracle_qHCom hs, hStepZ, hStepC, PMF.pure_bind]
    dsimp only [real]
    by_cases hA : (oz == some .aborted || oc == some .aborted) = true
    · simp only [hA, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    · simp only [hA, Bool.false_eq_true, ↓reduceIte]
      cases oz with
      | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      | some xz => cases xz with
        | committed _ =>
          cases oc with
          | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
          | some xc => cases xc with
            | openedLin _ v =>
              dsimp only; split_ifs <;> simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
            | _ => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
        | _ => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  have hAbEq : ((if rBank.comDelivered sz then some (HComAndOutput.committed sz)
        else if rBank.aborted then some .aborted else none) == some .aborted ||
      (if rBank.openDelivered lz then (rBank.opened lz).map (HComAndOutput.openedLin lz)
        else if rBank.aborted then some .aborted else none) == some .aborted) =
      ((!rBank.comDelivered sz && rBank.aborted) || (!rBank.openDelivered lz && rBank.aborted)) :=
    check2_aborted_eq rfl (by cases rBank.opened lz <;> rfl)
  cases hAb : ((!rBank.comDelivered sz && rBank.aborted) ||
      (!rBank.openDelivered lz && rBank.aborted)) with
  | true =>
    refine senderStep_pure_pointwise
      (by simp only [simComp, hAb, ↓reduceIte]; exact runWith_sender_abort sender otId)
      (hTr _) fun τ => by rw [hRealRun τ, hAbEq]; simp [hAb, realOf_sender_abort hs otId τ]
  | false =>
    cases hDel : (rBank.comDelivered sz && rBank.openDelivered lz) with
    | false =>
      refine senderStep_pure_pointwise
        (by simp only [simComp, hAb, hDel, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_pure]; rfl) (hTr _) fun τ => by
        rw [hRealRun τ, hAbEq]; simp only [hAb, Bool.false_eq_true, ↓reduceIte]
        cases h1 : rBank.comDelivered sz <;> cases h2 : rBank.openDelivered lz <;>
          cases h3 : rBank.aborted <;> simp_all
    | true =>
      obtain ⟨hd1, hd2⟩ := (Bool.and_eq_true _ _).mp hDel
      cases hv : rBank.opened lz with
      | none =>
        refine senderStep_pure_pointwise
          (by simp only [simComp, hAb, hDel, Bool.false_eq_true, ↓reduceIte, hv]; rfl)
          (hTr _) fun τ => by rw [hRealRun τ, hAbEq]; simp [hd1, hd2, hv]
      | some v =>
        cases hEq : (v == expected) with
        | true =>
          have hvEq : v = expected := beq_iff_eq.mp hEq
          obtain ⟨sim', ideal', hRunM, hPtM⟩ := hMatch hd1 hd2 (hvEq ▸ hv)
          refine senderStep_pure_pointwise
            (by simp only [simComp, hAb, hDel, Bool.false_eq_true, ↓reduceIte, hv, hEq]
                exact hRunM)
            (hTr _) fun τ => by
            rw [hRealRun τ, hAbEq]
            simp only [hd1, hd2, hv, Bool.not_true, Bool.false_and, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, Option.map_some, hEq]
            rw [hPtM τ]
        | false =>
          refine senderStep_pure_pointwise
            (by simp only [simComp, hAb, hDel, Bool.false_eq_true, ↓reduceIte, hv, hEq]
                exact runWith_sender_abort sender otId)
            (hTr _) fun τ => by
            rw [hRealRun τ, hAbEq]
            simp [hd1, hd2, hv, hEq, realOf_sender_abort hs otId τ]

/-! ### Deterministic `senderStep` phases -/

private theorem midKernel_senderStep_waitRecvRot {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (_hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (_hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .waitRecvRot d idx) :
    let rc := decodeRot κ idx
    let rBank := sim.simHCom.hcom.bank (1 - sender)
    let sb := bSlot (cap κ) κ otId rc.block rc.idx rc.side
    let sy := ySlot (cap κ) κ otId rc.block rc.idx rc.side
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if (!rBank.comDelivered sb && rBank.aborted) ||
          (!rBank.comDelivered sy && rBank.aborted) then do
        let _ ← queryNet (.inr (.abortOT sender otId sender))
        return (.ack, sim.setSender sender otId .aborted)
      else if rBank.comDelivered sb && rBank.comDelivered sy then
        let next := if idx + 1 < numRots κ then .waitRecvRot d (idx + 1) else .coinCommit d 0
        return (.ack, sim.setSender sender otId next)
      else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((r, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro rc rBank sb sy simComp
  have hTr : ∀ s', updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.senderStep sender otId))) sim s' track = track := fun s' => by
    simp [updateTrack, updateTrackSenderStep, hph, MidTrack.set_self_eq]
  have hRealRun : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let rd := realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) 0
      let ob := if rBank.comDelivered sb then some (HComAndOutput.committed sb)
        else if rBank.aborted then some .aborted else none
      let oy := if rBank.comDelivered sy then some (HComAndOutput.committed sy)
        else if rBank.aborted then some .aborted else none
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map (fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C
          (if ob == some .aborted || oy == some .aborted then
            { real with hyb := real.hyb.setSender sender otId .aborted }
          else if ob == some (.committed sb) && oy == some (.committed sy) then
            let next := if idx + 1 < numRots κ then SenderOTPhase.waitRecvRot rd (idx + 1)
              else .coinCommit rd 0
            { real with hyb := real.hyb.setSender sender otId next }
          else real)) := by
    intro τ real rd ob oy
    have hPh : real.hyb.senderPhase sender otId = .waitRecvRot rd idx := by
      simp [real, realOf, realSenderPhase, hs, hph, rd]
    have hQ := realBank_sender_query_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
      (sim := sim) (ideal := ideal) (track := track) (sender := sender) τ
    have hStepQ : ∀ id, real.hcom.stepInput sender (.queryCommit id) =
        (if rBank.comDelivered id then some (.committed id)
         else if rBank.aborted then some .aborted else none, real.hcom) := fun id => by
      dsimp only [real]
      simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
        hQ.1, hQ.2.2.1]; split_ifs <;> rfl
    have hD_b : (decodeRot κ idx).block = rc.block := rfl
    have hD_i : (decodeRot κ idx).idx = rc.idx := rfl
    have hD_s : (decodeRot κ idx).side = rc.side := rfl
    simp only [handleSenderStep, hPh, ProbOracleComp.runWith_bind,
      realSubOracle_qHCom hs, hStepQ, PMF.pure_bind]
    dsimp only [ob, oy, sb, sy]
    split_ifs <;> simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  by_cases hAb : ((!rBank.comDelivered sb && rBank.aborted) ||
      (!rBank.comDelivered sy && rBank.aborted)) = true
  · refine senderStep_pure_pointwise
      (by simp only [simComp, hAb, ↓reduceIte]; exact runWith_sender_abort sender otId)
      (hTr _) fun τ => ?_
    rw [hRealRun τ]
    have hAbR : ((if rBank.comDelivered sb then some (HComAndOutput.committed sb)
          else if rBank.aborted then some .aborted else none) == some .aborted ||
        (if rBank.comDelivered sy then some (HComAndOutput.committed sy)
          else if rBank.aborted then some .aborted else none) == some .aborted) = true := by
      cases h1 : rBank.comDelivered sb <;> cases h2 : rBank.comDelivered sy <;>
        cases h3 : rBank.aborted <;> simp_all
    simp only [hAbR, ↓reduceIte, realOf_sender_abort hs otId τ]
  · have hAbF : ((!rBank.comDelivered sb && rBank.aborted) ||
        (!rBank.comDelivered sy && rBank.aborted)) = false := Bool.eq_false_iff.mpr hAb
    have hAbRF : ((if rBank.comDelivered sb then some (HComAndOutput.committed sb)
          else if rBank.aborted then some .aborted else none) == some .aborted ||
        (if rBank.comDelivered sy then some (HComAndOutput.committed sy)
          else if rBank.aborted then some .aborted else none) == some .aborted) = false := by
      cases h1 : rBank.comDelivered sb <;> cases h2 : rBank.comDelivered sy <;>
        cases h3 : rBank.aborted <;> simp_all
    by_cases hOk : (rBank.comDelivered sb && rBank.comDelivered sy) = true
    · let next := if idx + 1 < numRots κ then SimSenderPhase.waitRecvRot d (idx + 1)
        else .coinCommit d 0
      refine senderStep_pure_pointwise
        (by simp only [simComp, hAbF, hOk, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_pure]; rfl) (hTr _) fun τ => ?_
      rw [hRealRun τ]
      simp only [Bool.and_eq_true] at hOk
      simp only [↓reduceIte, hOk.1, hOk.2, beq_self_eq_true,
        Bool.and_self]
      have hPhEq := realOf_sender_sameTrack (C := C) (cap := cap) (otCap := otCap) (κ := κ)
        (sim := sim) (ideal := ideal) (track := track) (sender := sender) (otId := otId) next τ
      rw [hPhEq]; congr 1; congr 1; congr 1
      simp only [realSenderPhase, hs, ↓reduceIte, ComOTSimState.setSender, Function.update_self,
        next]
      by_cases hlt : idx + 1 < numRots κ <;> (simp only [hlt, ↓reduceIte]; rfl)
    · have hOkF : (rBank.comDelivered sb && rBank.comDelivered sy) = false :=
        Bool.eq_false_iff.mpr hOk
      refine senderStep_pure_pointwise
        (by simp only [simComp, hAbF, hOkF, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_pure]; rfl) (hTr _) fun τ => ?_
      rw [hRealRun τ]
      have hOkRF : ((if rBank.comDelivered sb then some (HComAndOutput.committed sb)
            else if rBank.aborted then some .aborted else none) == some (.committed sb) &&
          (if rBank.comDelivered sy then some (HComAndOutput.committed sy)
            else if rBank.aborted then some .aborted else none) == some (.committed sy)) =
              false := by
        cases h1 : rBank.comDelivered sb <;> cases h2 : rBank.comDelivered sy <;>
          cases h3 : rBank.aborted <;> simp_all
      simp only [hAbRF, hOkRF, Bool.false_eq_true, ↓reduceIte]

private theorem midKernel_senderStep_auditVerify {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .auditVerify d idx) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let cBit := d.cSBits idx ^^ d.cRBits idx
    let rIdx := rotIdx κ j k cBit
    let lb := [bSlot (cap κ) κ otId j k cBit]
    let ly := [ySlot (cap κ) κ otId j k cBit]
    let rBank := sim.simHCom.hcom.bank (1 - sender)
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if (!rBank.openDelivered lb && rBank.aborted) ||
          (!rBank.openDelivered ly && rBank.aborted) then do
        let _ ← queryNet (.inr (.abortOT sender otId sender))
        return (.ack, sim.setSender sender otId .aborted)
      else if rBank.openDelivered lb && rBank.openDelivered ly then
        match rBank.opened lb, rBank.opened ly with
        | some bVal, some yVal =>
          let expected := (sim.simABits sender otId rIdx bVal).getD false
          if yVal == expected then
            let next := if idx + 1 < numPairs κ then .auditVerify d (idx + 1) else .waitDelta d 0
            return (.ack, sim.setSender sender otId next)
          else do
            let _ ← queryNet (.inr (.abortOT sender otId sender))
            return (.ack, sim.setSender sender otId .aborted)
        | _, _ => return (.ack, sim)
      else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((r, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro j k cBit rIdx lb ly rBank simComp
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hS0.idxBounds
  have hdec := decodePair_lt hidx
  have hCAll : (track sender otId).sOpenedCoin = numPairs κ := by
    simpa [hph] using hS0.sOpenedCoinEq
  have hAl1 : (track sender otId).sOpenedAlign = 1 := by simpa [hph] using hS0.sOpenedAlignEq
  have hEF : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  have hcSEq : d.cSBits idx = (track sender otId).sCS idx := hT0.1 idx (hCAll ▸ hidx)
  have hcREq : d.cRBits idx = (track sender otId).sCR idx :=
    hT0.2.1 idx (by simp [hph, SimSenderPhase.stage, hidx])
  have hrIdxLt : rIdx < numRots κ := rotIdx_lt hdec.1 hdec.2 cBit
  have hABSome : ∀ β : Bool, (sim.simABits sender otId rIdx β).isSome = true := by
    intro β
    have hcAud : cBit = ((track sender otId).sCS idx ^^ (track sender otId).sCR idx) :=
      congrArg₂ Bool.xor hcSEq hcREq
    by_cases hrC : (1 - sender) ∈ C
    · have hTr := hS0.corruptRecvCoinOpenTrack hrC idx (hCAll ▸ hidx)
      cases β
      · simpa only [rIdx, j, k, hcAud] using hTr.1
      · simpa only [rIdx, j, k, hcAud] using hTr.2.1
    · have hAud := hS0.honestAudOpened hrC idx (hCAll ▸ hidx)
      cases β
      · obtain ⟨a0, ha0, _⟩ := hAud.2.1
        simpa only [rIdx, j, k, hcAud, Option.isSome_some] using congrArg Option.isSome ha0
      · obtain ⟨a1, ha1, _⟩ := hAud.2.2
        simpa only [rIdx, j, k, hcAud, Option.isSome_some] using congrArg Option.isSome ha1
  have hLbNU : lb.all (· < cap κ) = false := by
    simp [lb, bSlot, otBase]; omega
  have hLyNU : ly.all (· < cap κ) = false := by
    simp [ly, ySlot, otBase]; omega
  have hTr : ∀ s', updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.senderStep sender otId))) sim s' track = track := fun s' => by
    simp [updateTrack, updateTrackSenderStep, hph, MidTrack.set_self_eq]
  have hRealRun : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let rd := realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
      let ob := if rBank.openDelivered lb then (rBank.opened lb).map (HComAndOutput.openedLin lb)
        else if rBank.aborted then some .aborted else none
      let oy := if rBank.openDelivered ly then (rBank.opened ly).map (HComAndOutput.openedLin ly)
        else if rBank.aborted then some .aborted else none
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map (fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C
          (if ob == some .aborted || oy == some .aborted then
            { real with hyb := real.hyb.setSender sender otId .aborted }
          else match ob, oy with
            | some (.openedLin _ bVal), some (.openedLin _ yVal) =>
              let expected := (sim.simABits sender otId rIdx bVal).getD false
              if yVal == expected then
                let next := if idx + 1 < numPairs κ then SenderOTPhase.auditVerify rd (idx + 1)
                  else .waitDelta rd 0
                { real with hyb := real.hyb.setSender sender otId next }
              else { real with hyb := real.hyb.setSender sender otId .aborted }
            | _, _ => real)) := by
    intro τ real rd ob oy
    have hPh : real.hyb.senderPhase sender otId = .auditVerify rd idx := by
      simp [real, realOf, realSenderPhase, hs, hph, rd]
    have hrdCS : rd.cSBits idx = d.cSBits idx := by
      simp [rd, realSenderData, hidx, effCS, hCAll, hcSEq]
    have hrdA : ∀ bVal, (if bVal then rd.a1Bits rIdx else rd.a0Bits rIdx) =
        (sim.simABits sender otId rIdx bVal).getD false := by
      intro bVal
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hABSome bVal)
      cases bVal <;>
        simp [rd, realSenderData, hrIdxLt, effA_eq_rawA_of_before_align (by omega) hEF, rawA, hv]
    have hQ := realBank_sender_query_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
      (sim := sim) (ideal := ideal) (track := track) (sender := sender) τ
    have hStepB : real.hcom.stepInput sender (.queryOpen lb) = (ob, real.hcom) := by
      dsimp only [real]
      simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
        hQ.2.1, hQ.2.2.1, hQ.2.2.2.1 lb hLbNU]
      dsimp only [ob]; split_ifs <;> try rfl
      cases rBank.opened lb <;> rfl
    have hStepY : real.hcom.stepInput sender (.queryOpen ly) = (oy, real.hcom) := by
      dsimp only [real]
      simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
        hQ.2.1, hQ.2.2.1, hQ.2.2.2.1 ly hLyNU]
      dsimp only [oy]; split_ifs <;> try rfl
      cases rBank.opened ly <;> rfl
    have hD_j : idx / privRep κ = j := rfl
    have hD_k : idx % privRep κ = k := rfl
    have hrdCR : rd.cRBits idx = d.cRBits idx := rfl
    have hStepB' : real.hcom.stepInput sender
        (.queryOpen [bSlot (cap κ) κ otId j k (d.cSBits idx ^^ d.cRBits idx)]) =
        (ob, real.hcom) := hStepB
    have hStepY' : real.hcom.stepInput sender
        (.queryOpen [ySlot (cap κ) κ otId j k (d.cSBits idx ^^ d.cRBits idx)]) =
        (oy, real.hcom) := hStepY
    simp only [handleSenderStep, hPh, hrdCS, hrdCR, hD_j, hD_k,
      ProbOracleComp.runWith_bind, realSubOracle_qHCom hs, hStepB', hStepY', PMF.pure_bind]
    by_cases hA : (ob == some .aborted || oy == some .aborted) = true
    · simp only [hA, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    · simp only [hA, Bool.false_eq_true, ↓reduceIte]
      cases ob with
      | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      | some xb => cases xb with
        | openedLin _ bVal =>
          cases oy with
          | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
          | some xy => cases xy with
            | openedLin _ yVal =>
              have hrdA' : (if bVal then rd.a1Bits (rotIdx κ j k (d.cSBits idx ^^ d.cRBits idx))
                  else rd.a0Bits (rotIdx κ j k (d.cSBits idx ^^ d.cRBits idx))) =
                  (sim.simABits sender otId rIdx bVal).getD false := hrdA bVal
              simp only [hrdA']; split_ifs <;> simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
            | _ => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
        | _ => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  have hAbEq : ((if rBank.openDelivered lb then (rBank.opened lb).map (HComAndOutput.openedLin lb)
        else if rBank.aborted then some .aborted else none) == some .aborted ||
      (if rBank.openDelivered ly then (rBank.opened ly).map (HComAndOutput.openedLin ly)
        else if rBank.aborted then some .aborted else none) == some .aborted) =
      ((!rBank.openDelivered lb && rBank.aborted) || (!rBank.openDelivered ly && rBank.aborted)) :=
    check2_aborted_eq (by cases rBank.opened lb <;> rfl) (by cases rBank.opened ly <;> rfl)
  cases hAb : ((!rBank.openDelivered lb && rBank.aborted) ||
      (!rBank.openDelivered ly && rBank.aborted)) with
  | true =>
    refine senderStep_pure_pointwise
      (by simp only [simComp, hAb, ↓reduceIte]; exact runWith_sender_abort sender otId)
      (hTr _) fun τ => by rw [hRealRun τ, hAbEq]; simp [hAb, realOf_sender_abort hs otId τ]
  | false =>
    have hAbF : ((!rBank.openDelivered lb && rBank.aborted) ||
        (!rBank.openDelivered ly && rBank.aborted)) = false := hAb
    have hAbRF : ((if rBank.openDelivered lb then (rBank.opened lb).map (HComAndOutput.openedLin lb)
          else if rBank.aborted then some .aborted else none) == some .aborted ||
        (if rBank.openDelivered ly then (rBank.opened ly).map (HComAndOutput.openedLin ly)
          else if rBank.aborted then some .aborted else none) == some .aborted) = false :=
      hAbEq.trans hAb
    by_cases hDel : (rBank.openDelivered lb && rBank.openDelivered ly) = true
    · simp only [Bool.and_eq_true] at hDel
      cases hbVal : rBank.opened lb with
      | none =>
        refine senderStep_pure_pointwise
          (by simp only [simComp, ↓reduceIte, hDel.1, hDel.2, Bool.and_self, hbVal]; rfl)
          (hTr _) fun τ => by rw [hRealRun τ]; simp [hDel.1, hDel.2, hbVal]
      | some bVal =>
        cases hyVal : rBank.opened ly with
        | none =>
          refine senderStep_pure_pointwise
            (by simp only [simComp, ↓reduceIte, hDel.1, hDel.2, Bool.and_self, hbVal, hyVal]; rfl)
            (hTr _) fun τ => by rw [hRealRun τ]; simp [hDel.1, hDel.2, hbVal, hyVal]
        | some yVal =>
          by_cases hEq : (yVal == (sim.simABits sender otId rIdx bVal).getD false) = true
          · let next := if idx + 1 < numPairs κ then SimSenderPhase.auditVerify d (idx + 1)
              else .waitDelta d 0
            refine senderStep_pure_pointwise
              (by simp only [simComp, ↓reduceIte, hDel.1, hDel.2,
                Bool.and_self, hbVal, hyVal, hEq]; rfl)
              (hTr _) fun τ => ?_
            rw [hRealRun τ]
            simp only [hAbRF, Bool.false_eq_true, ↓reduceIte]
            simp only [hDel.1, hDel.2, hbVal, hyVal, Option.map_some, hEq, ↓reduceIte]
            have hPhEq := realOf_sender_sameTrack (C := C) (cap := cap) (otCap := otCap) (κ := κ)
              (sim := sim) (ideal := ideal) (track := track) (sender := sender) (otId :=
                otId) next τ
            rw [hPhEq]; congr 1; congr 1; congr 1; congr 1
            simp only [realSenderPhase, hs, ↓reduceIte, ComOTSimState.setSender,
              Function.update_self, next]
            by_cases hlt : idx + 1 < numPairs κ <;> (simp only [hlt, ↓reduceIte]; rfl)
          · have hEqF : (yVal == (sim.simABits sender otId rIdx bVal).getD false) = false :=
              Bool.eq_false_iff.mpr hEq
            refine senderStep_pure_pointwise
              (by simp only [simComp, hAbF, Bool.false_eq_true, ↓reduceIte]
                  simp only [hDel.1, hDel.2, Bool.and_self, hbVal, hyVal, hEqF,
                    Bool.false_eq_true, ↓reduceIte]
                  exact runWith_sender_abort sender otId)
              (hTr _) fun τ => ?_
            rw [hRealRun τ]
            simp only [hAbRF, Bool.false_eq_true, ↓reduceIte]
            simp only [hDel.1, hDel.2, hbVal, hyVal, Option.map_some, hEqF,
              Bool.false_eq_true, ↓reduceIte, realOf_sender_abort hs otId τ]
    · have hDelF : (rBank.openDelivered lb && rBank.openDelivered ly) = false :=
        Bool.eq_false_iff.mpr hDel
      refine senderStep_pure_pointwise
        (by simp only [simComp, hAbF, Bool.false_eq_true, ↓reduceIte]
            simp only [hDelF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]
            rfl) (hTr _) fun τ => ?_
      rw [hRealRun τ]
      simp only [hAbRF, Bool.false_eq_true, ↓reduceIte]
      cases h1 : rBank.openDelivered lb <;> cases h2 : rBank.openDelivered ly <;>
        cases h3 : rBank.aborted <;> simp_all

private theorem midKernel_senderStep_waitDelta {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .waitDelta d idx) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let sSide := !(d.cSBits idx ^^ d.cRBits idx)
    let ld := [bSlot (cap κ) κ otId j k sSide, uSlot (cap κ) κ otId]
    let rBank := sim.simHCom.hcom.bank (1 - sender)
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if !rBank.openDelivered ld && rBank.aborted then do
        let _ ← queryNet (.inr (.abortOT sender otId sender))
        return (.ack, sim.setSender sender otId .aborted)
      else if rBank.openDelivered ld then
        match rBank.opened ld with
        | some deltaVal =>
          let d' : SimSenderData := { d with deltaBits := Function.update d.deltaBits idx deltaVal }
          let next :=
            if idx + 1 < numPairs κ then .waitDelta d' (idx + 1)
            else if 1 < majWidth κ then .openAlign d' 1
            else .verifyZ d' 0
          return (.ack, sim.setSender sender otId next)
        | none => return (.ack, sim)
      else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((r, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro j k sSide ld rBank simComp
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hS0.idxBounds
  have hCAll : (track sender otId).sOpenedCoin = numPairs κ := by
    simpa [hph] using hS0.sOpenedCoinEq
  have hAl1 : (track sender otId).sOpenedAlign = 1 := by simpa [hph] using hS0.sOpenedAlignEq
  have hEF : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  have hcSEq : d.cSBits idx = (track sender otId).sCS idx := hT0.1 idx (hCAll ▸ hidx)
  have hLdNU : ld.all (· < cap κ) = false := by simp [ld, bSlot, uSlot, otBase]; omega
  have hRealRun : ∀ τ : FullTape (otCap κ) κ,
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let rd := realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
      let od := if rBank.openDelivered ld then (rBank.opened ld).map (HComAndOutput.openedLin ld)
        else if rBank.aborted then some .aborted else none
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map (fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
        packReal cap otCap κ C
          (match od with
          | some .aborted => { real with hyb := real.hyb.setSender sender otId .aborted }
          | some (.openedLin _ deltaVal) =>
            let rd' : SenderOTData :=
              { rd with deltaBits := Function.update rd.deltaBits idx deltaVal }
            let next := if idx + 1 < numPairs κ then SenderOTPhase.waitDelta rd' (idx + 1)
              else if 1 < majWidth κ then .openAlign rd' 1 else .verifyZ rd' 0
            { real with hyb := real.hyb.setSender sender otId next }
          | _ => real)) := by
    intro τ real rd od
    have hPh : real.hyb.senderPhase sender otId = .waitDelta rd idx := by
      simp [real, realOf, realSenderPhase, hs, hph, rd]
    have hrdCS : rd.cSBits idx = d.cSBits idx := by
      simp [rd, realSenderData, hidx, effCS, hCAll, hcSEq]
    have hQ := realBank_sender_query_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
      (sim := sim) (ideal := ideal) (track := track) (sender := sender) τ
    have hStepD : real.hcom.stepInput sender (.queryOpen ld) = (od, real.hcom) := by
      dsimp only [real]
      simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
        hQ.2.1, hQ.2.2.1, hQ.2.2.2.1 ld hLdNU]
      dsimp only [od]; split_ifs <;> try rfl
      cases rBank.opened ld <;> rfl
    have hD_j : idx / privRep κ = j := rfl
    have hD_k : idx % privRep κ = k := rfl
    have hrdCR : rd.cRBits idx = d.cRBits idx := rfl
    have hStepD' : real.hcom.stepInput sender
        (.queryOpen [bSlot (cap κ) κ otId j k !(d.cSBits idx ^^ d.cRBits idx),
          uSlot (cap κ) κ otId]) = (od, real.hcom) := hStepD
    simp only [handleSenderStep, hPh, hrdCS, hrdCR, hD_j, hD_k,
      ProbOracleComp.runWith_bind, realSubOracle_qHCom hs, hStepD', PMF.pure_bind]
    cases od with
    | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    | some x => cases x <;> simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  have hD_j : idx / privRep κ = j := rfl
  have hD_k : idx % privRep κ = k := rfl
  by_cases hAb : (!rBank.openDelivered ld && rBank.aborted) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAb
    have hAb1 : (sim.simHCom.hcom.bank (1 - sender)).openDelivered
        [bSlot (cap κ) κ otId j k !(d.cSBits idx ^^ d.cRBits idx),
          uSlot (cap κ) κ otId] = false := hAb.1
    refine senderStep_pure_pointwise
      (by simp only [simComp, hAb.1, hAb.2, Bool.not_false, Bool.and_self, ↓reduceIte]
          exact runWith_sender_abort sender otId)
      (by simp only [updateTrack, hs, not_false_eq_true, hot, and_self, ↓reduceIte,
            updateTrackSenderStep, hph, hD_j, hD_k, hAb1, Bool.false_eq_true,
            ↓reduceIte, MidTrack.set_self_eq]; rfl)
      fun τ => by
        rw [hRealRun τ]; simp [hAb.1, hAb.2, realOf_sender_abort hs otId τ]
  · have hAbF : (!rBank.openDelivered ld && rBank.aborted) = false := Bool.eq_false_iff.mpr hAb
    by_cases hDel : rBank.openDelivered ld = true
    · have hDel1 : (sim.simHCom.hcom.bank (1 - sender)).openDelivered
          [bSlot (cap κ) κ otId j k !(d.cSBits idx ^^ d.cRBits idx),
            uSlot (cap κ) κ otId] = true := hDel
      cases hVal : rBank.opened ld with
      | none =>
        have hVal1 : (sim.simHCom.hcom.bank (1 - sender)).opened
            [bSlot (cap κ) κ otId j k !(d.cSBits idx ^^ d.cRBits idx),
              uSlot (cap κ) κ otId] = none := hVal
        refine senderStep_pure_pointwise
          (by simp only [simComp, hDel, hVal, ↓reduceIte]; rfl)
          (by simp only [updateTrack, hs, not_false_eq_true, hot, and_self, ↓reduceIte,
            updateTrackSenderStep, hph, hD_j, hD_k, hDel1, hVal1, ↓reduceIte,
            MidTrack.set_self_eq]; rfl)
          fun τ => by rw [hRealRun τ]; simp [hDel, hVal]
      | some deltaVal =>
        have hVal1 : (sim.simHCom.hcom.bank (1 - sender)).opened
            [bSlot (cap κ) κ otId j k !(d.cSBits idx ^^ d.cRBits idx), uSlot (cap κ) κ otId] =
            some deltaVal := hVal
        let d' : SimSenderData := { d with deltaBits := Function.update d.deltaBits idx deltaVal }
        let next := if idx + 1 < numPairs κ then SimSenderPhase.waitDelta d' (idx + 1)
          else if 1 < majWidth κ then .openAlign d' 1 else .verifyZ d' 0
        let tr1 : SlotTrack :=
          { track sender otId with
            sDelta := Function.update (track sender otId).sDelta idx deltaVal }
        let track' := track.set sender otId tr1
        refine senderStep_pure_pointwise
          (by simp only [simComp, hDel, hVal, ↓reduceIte]; rfl)
          (by simp only [updateTrack, hs, not_false_eq_true, hot, and_self, ↓reduceIte,
            updateTrackSenderStep, hph, hD_j, hD_k, hDel1, hVal1]; rfl)
          fun τ => ?_
        rw [hRealRun τ]; simp only [hDel, hVal, Option.map_some, ↓reduceIte]
        have hDEq := realSenderData_congr_beforeAlign (C := C) (c := cap κ) (κ := κ)
          (sender := sender) (otId := otId) (sim := sim) (ideal := ideal)
          (tr := track sender otId) (tr' := track' sender otId) (st := getSlotTape τ sender otId)
          (d := d) (d' := d') (next := next) hAl1 hEF (by simp [track', MidTrack.set, tr1, hAl1])
          (by simp [track', MidTrack.set, tr1, hEF]) (by simp [track', MidTrack.set, tr1])
          (by simp [track', MidTrack.set, tr1]) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hStep := realOf_sender_beforeAlign_step (C := C) (cap := cap) (otCap := otCap)
          next tr1 hAl1 hEF ⟨hAl1, hEF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          τ (let rd' := { realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
              (getSlotTape τ sender otId) d (numRots κ) (numPairs κ) with
            deltaBits := Function.update (realSenderData C (cap κ) κ sender otId sim ideal
              (track sender otId) (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)).deltaBits
              idx deltaVal }
           if idx + 1 < numPairs κ then .waitDelta rd' (idx + 1)
           else if 1 < majWidth κ then .openAlign rd' 1 else .verifyZ rd' 0)
          (by simp only [realSenderPhase, hs, ↓reduceIte, ComOTSimState.setSender,
                Function.update_self, next]
              by_cases h1 : idx + 1 < numPairs κ
              · simp only [h1, ↓reduceIte]
                exact congrArg (fun x => SenderOTPhase.waitDelta x (idx + 1)) hDEq
              · by_cases h2 : 1 < majWidth κ <;> simp only [h1, h2, ↓reduceIte]
                · exact congrArg (fun x => SenderOTPhase.openAlign x 1) hDEq
                · exact congrArg (fun x => SenderOTPhase.verifyZ x 0) hDEq)
        exact congrArg (fun r => PMF.pure ((.inr (.inl .ack) :
          RoutedNetR ComOTOutput ComOTFullNetR), packReal cap otCap κ C r)) hStep
    · have hDelF : rBank.openDelivered ld = false := Bool.eq_false_iff.mpr hDel
      have hDelF1 : (sim.simHCom.hcom.bank (1 - sender)).openDelivered
          [bSlot (cap κ) κ otId j k !(d.cSBits idx ^^ d.cRBits idx),
            uSlot (cap κ) κ otId] = false := hDelF
      have hAbBank : rBank.aborted = false := by
        cases h : rBank.aborted <;> simp_all
      refine senderStep_pure_pointwise
        (by simp only [simComp, hAbF, Bool.false_eq_true, ↓reduceIte]
            simp only [hDelF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]; rfl)
        (by simp only [updateTrack, hs, not_false_eq_true, hot, and_self, ↓reduceIte,
          updateTrackSenderStep, hph, hD_j, hD_k, hDelF1, Bool.false_eq_true,
          ↓reduceIte, MidTrack.set_self_eq]; rfl)
        fun τ => by rw [hRealRun τ]; simp [hDelF, hAbBank]

private theorem midKernel_senderStep_verifyZ {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {j : ℕ}
    (hph : sim.simSender sender otId = .verifyZ d j) :
    let surv := survSide κ d.cSBits d.cRBits j
    let d0 := d.align0 j
    let d1 := d.align1 j
    let sz := zSlot (cap κ) κ otId j
    let lz := zCheckList (cap κ) κ otId surv j d0 d1
    let rBank := sim.simHCom.hcom.bank (1 - sender)
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if (!rBank.comDelivered sz && rBank.aborted) ||
          (!rBank.openDelivered lz && rBank.aborted) then do
        let _ ← queryNet (.inr (.abortOT sender otId sender))
        return (.ack, sim.setSender sender otId .aborted)
      else if rBank.comDelivered sz && rBank.openDelivered lz then
        match rBank.opened lz with
        | some v =>
          if v == d0 then
            let next := if j + 1 < majWidth κ then .verifyZ d (j + 1) else .verifyCirc d 0
            return (.ack, sim.setSender sender otId next)
          else do
            let _ ← queryNet (.inr (.abortOT sender otId sender))
            return (.ack, sim.setSender sender otId .aborted)
        | none => return (.ack, sim)
      else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((r, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro surv d0 d1 sz lz rBank simComp
  have hS0 := hInv.senderSlot sender hs otId hot
  have hj : j < majWidth κ := by simpa [hph] using hS0.idxBounds
  have hCAll : (track sender otId).sOpenedCoin = numPairs κ := by
    simpa [hph] using hS0.sOpenedCoinEq
  have hT0 := hS0.trackDataMatch d (by simp [hph, SimSenderPhase.data?])
  have hLzNU : lz.all (· < cap κ) = false := by simp [lz, zCheckList, zSlot, otBase]; omega
  let next := if j + 1 < majWidth κ then SimSenderPhase.verifyZ d (j + 1) else .verifyCirc d 0
  refine senderStep_checkComOpen hs hLzNU
    (fun s' => by simp [updateTrack, updateTrackSenderStep, hph, MidTrack.set_self_eq])
    (fun τ => by
      dsimp only
      set rd := realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
        (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
      have hPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.senderPhase sender otId =
          .verifyZ rd j := by simp [realOf, realSenderPhase, hs, hph, rd]
      have hLzEq : zCheckList (cap κ) κ otId (survSide κ rd.cSBits rd.cRBits j) j
          (rd.align0 j) (rd.align1 j) = lz := by
        simp only [lz, zCheckList, rd, realSenderData, d0, d1, surv]
        congr 1; congr 1
        apply List.map_congr_left; intro k hk
        rw [List.mem_range] at hk
        have hp := pairIdx_lt hj hk
        simp [survSide, hp, effCS, hCAll, hT0.1 _ (hCAll ▸ hp)]
      simp only [handleSenderStep, hPh]; rw [hLzEq]; simp only [rd, realSenderData, d0]; rfl)
    fun _ _ _ => ⟨sim.setSender sender otId next,
      ideal, ProbOracleComp.runWith_pure _ _ _, fun τ => by
        have hPhEq := realOf_sender_sameTrack (C := C) (cap := cap) (otCap := otCap) (κ := κ)
          (sim := sim) (ideal := ideal) (track := track) (sender := sender) (otId := otId) next τ
        rw [hPhEq]; congr 1; congr 1
        simp only [realSenderPhase, hs, ↓reduceIte, ComOTSimState.setSender,
          Function.update_self, next]
        by_cases hlt : j + 1 < majWidth κ <;> (simp only [hlt, ↓reduceIte]; rfl)⟩

private theorem midKernel_senderStep_verifyCirc {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (_hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (_hot : otId < otCap κ) {d : SimSenderData} {g : ℕ}
    (hph : sim.simSender sender otId = .verifyCirc d g) :
    let r := 1 - sender
    let rBank := sim.simHCom.hcom.bank r
    let circ := majCircuit κ
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      match circ.gates[g]? with
      | none => return (.ack, sim.setSender sender otId (.waitD d))
      | some gate =>
        let dstSlot := majWireSlot (cap κ) κ otId gate.dst
        if !rBank.comDelivered dstSlot && rBank.aborted then do
          let _ ← queryNet (.inr (.abortOT sender otId sender))
          return (.ack, sim.setSender sender otId .aborted)
        else match gate with
          | .xor dst srcs const =>
            let lx := circXorList (cap κ) κ otId dst srcs
            if !rBank.openDelivered lx && rBank.aborted then do
              let _ ← queryNet (.inr (.abortOT sender otId sender))
              return (.ack, sim.setSender sender otId .aborted)
            else if rBank.comDelivered dstSlot && rBank.openDelivered lx then
              match rBank.opened lx with
              | some v =>
                if v == const then
                  let next := if g + 1 < circ.gates.length then .verifyCirc d (g + 1) else .waitD d
                  return (.ack, sim.setSender sender otId next)
                else do
                  let _ ← queryNet (.inr (.abortOT sender otId sender))
                  return (.ack, sim.setSender sender otId .aborted)
              | none => return (.ack, sim)
            else return (.ack, sim)
          | .and _ a b =>
            let sa := majWireSlot (cap κ) κ otId a
            let sb := majWireSlot (cap κ) κ otId b
            match sim.simHCom.andSlots r dstSlot with
            | .verified a' b' =>
              if a' = sa && b' = sb then
                if rBank.comDelivered dstSlot then
                  let next := if g + 1 < circ.gates.length then .verifyCirc d (g + 1) else .waitD d
                  return (.ack, sim.setSender sender otId next)
                else return (.ack, sim)
              else if rBank.aborted then do
                let _ ← queryNet (.inr (.abortOT sender otId sender))
                return (.ack, sim.setSender sender otId .aborted)
              else return (.ack, sim)
            | .aborted => do
              let _ ← queryNet (.inr (.abortOT sender otId sender))
              return (.ack, sim.setSender sender otId .aborted)
            | .idle | .pending _ _ =>
              if rBank.aborted then do
                let _ ← queryNet (.inr (.abortOT sender otId sender))
                return (.ack, sim.setSender sender otId .aborted)
              else return (.ack, sim)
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
  intro r rBank circ simComp
  have hTr : ∀ s', updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.senderStep sender otId))) sim s' track = track := fun s' => by
    simp [updateTrack, updateTrackSenderStep, hph, MidTrack.set_self_eq]
  cases hg : circ.gates[g]? with
  | none =>
    refine senderStep_pure_pointwise
      (by simp only [simComp, hg, ProbOracleComp.runWith_pure]; rfl) (hTr _) fun τ => ?_
    have hPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.senderPhase sender otId =
        .verifyCirc (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
          (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) g := by
      simp [realOf, realSenderPhase, hs, hph]
    simp only [handleSenderStep, hPh, circ] at *
    simp only [hg, ProbOracleComp.runWith_pure, PMF.pure_map]
    have hPhEq := realOf_sender_sameTrack (C := C) (cap := cap) (otCap := otCap) (κ := κ)
      (sim := sim) (ideal := ideal) (track := track) (sender := sender) (otId := otId) (.waitD d) τ
    rw [hPhEq]; congr 1; congr 1; congr 1; congr 1
    simp only [realSenderPhase, hs, ↓reduceIte, ComOTSimState.setSender, Function.update_self]
    rfl
  | some gate =>
    have hg' : (majCircuit κ).gates[g]? = some gate := hg
    let dstSlot := majWireSlot (cap κ) κ otId gate.dst
    have hDstGe : ¬(dstSlot < cap κ) := by
      unfold dstSlot majWireSlot zSlot circWireSlot otBase; split_ifs <;> omega
    have hComQ : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput sender
        (.queryCommit (majWireSlot (cap κ) κ otId gate.dst)) =
        (if rBank.comDelivered dstSlot then some (.committed dstSlot)
         else if rBank.aborted then some .aborted else none,
         (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := fun τ => by
      have hQ := realBank_sender_query_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
        (sim := sim) (ideal := ideal) (track := track) (sender := sender) τ
      simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
        hQ.1, hQ.2.2.1]; dsimp only [dstSlot]; split_ifs <;> rfl
    by_cases hAb1 : (!rBank.comDelivered dstSlot && rBank.aborted) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAb1
      refine senderStep_pure_pointwise
        (by simp only [simComp, hg, dstSlot, hAb1.1, hAb1.2, Bool.not_false, Bool.and_self,
              ↓reduceIte]
            exact runWith_sender_abort sender otId)
        (hTr _) fun τ => ?_
      have hPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.senderPhase sender otId =
          .verifyCirc (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) g := by
        simp [realOf, realSenderPhase, hs, hph]
      simp only [handleSenderStep, hPh, hg', ProbOracleComp.runWith_bind, realSubOracle_qHCom hs,
        hComQ τ, hAb1.1, hAb1.2, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
        beq_self_eq_true, ProbOracleComp.runWith_pure, PMF.pure_map,
        realOf_sender_abort hs otId τ]
    · have hAb1F : (!rBank.comDelivered dstSlot && rBank.aborted) = false :=
        Bool.eq_false_iff.mpr hAb1
      have hOcNeAb : ((if rBank.comDelivered dstSlot then some (HComAndOutput.committed dstSlot)
          else if rBank.aborted then some .aborted else none) == some .aborted) = false := by
        cases h1 : rBank.comDelivered dstSlot <;> cases h2 : rBank.aborted <;> simp_all
      cases gate with
      | xor dst srcs const =>
        let lx := circXorList (cap κ) κ otId dst srcs
        have hAb1F' : (!rBank.comDelivered (majWireSlot (cap κ) κ otId dst) && rBank.aborted) =
            false := hAb1F
        have hLxNU : lx.all (· < cap κ) = false := by
          simp [lx, circXorList, majWireSlot, zSlot, circWireSlot, otBase]; split_ifs <;> omega
        have hOpQ : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput sender
            (.queryOpen lx) =
            (if rBank.openDelivered lx then (rBank.opened lx).map (HComAndOutput.openedLin lx)
             else if rBank.aborted then some .aborted else none,
             (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := fun τ => by
          have hQ := realBank_sender_query_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
            (sim := sim) (ideal := ideal) (track := track) (sender := sender) τ
          simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
            hQ.2.1, hQ.2.2.1, hQ.2.2.2.1 lx hLxNU]
          split_ifs <;> try rfl
          cases rBank.opened lx <;> rfl
        have hComQ_x : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput sender
            (.queryCommit (majWireSlot (cap κ) κ otId dst)) =
            (if rBank.comDelivered dstSlot then some (.committed dstSlot)
             else if rBank.aborted then some .aborted else none,
             (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := hComQ
        have hOpQ_x : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput sender
            (.queryOpen (circXorList (cap κ) κ otId dst srcs)) =
            (if rBank.openDelivered lx then (rBank.opened lx).map (HComAndOutput.openedLin lx)
             else if rBank.aborted then some .aborted else none,
             (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := hOpQ
        have hRunXor : ∀ τ,
            let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
            let rd := realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
              (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
            let oc := if rBank.comDelivered dstSlot then some (HComAndOutput.committed dstSlot)
              else if rBank.aborted then some .aborted else none
            let oo :=
                if rBank.openDelivered lx then (rBank.opened lx).map (HComAndOutput.openedLin lx)
              else if rBank.aborted then some .aborted else none
            (ProbOracleComp.runWith (realSubOracle C)
                (handleSenderStep (cap κ) κ sender otId real.hyb)
                (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
              ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
                packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
            PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C
                (if oo == some .aborted then
                  { real with hyb := real.hyb.setSender sender otId .aborted }
                else match oc, oo with
                  | some (.committed _), some (.openedLin _ v) =>
                    if v == const then
                      let next :=
                          if g + 1 < circ.gates.length then SenderOTPhase.verifyCirc rd (g + 1)
                        else .waitD rd
                      { real with hyb := real.hyb.setSender sender otId next }
                    else { real with hyb := real.hyb.setSender sender otId .aborted }
                  | _, _ => real)) := by
          intro τ real rd oc oo
          have hPh : real.hyb.senderPhase sender otId = .verifyCirc rd g := by
            simp [real, realOf, realSenderPhase, hs, hph, rd]
          have hComQ_x' : real.hcom.stepInput sender (.queryCommit (majWireSlot (cap κ) κ otId
              dst)) =
              (oc, real.hcom) := hComQ_x τ
          have hOpQ_x' : real.hcom.stepInput sender (.queryOpen (circXorList (cap κ) κ otId dst
              srcs)) =
              (oo, real.hcom) := hOpQ_x τ
          have hOcNeAb' : (oc == some .aborted) = false := hOcNeAb
          simp only [handleSenderStep, hPh, hg', MajGate.dst, ProbOracleComp.runWith_bind,
            realSubOracle_qHCom hs, hComQ_x', hOcNeAb', Bool.false_eq_true, ↓reduceIte,
            hOpQ_x', PMF.pure_bind]
          by_cases hA2 : (oo == some .aborted) = true
          · simp only [hA2, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
          · simp only [hA2, Bool.false_eq_true, ↓reduceIte]
            cases oc with
            | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
            | some xc => cases xc with
              | committed _ =>
                cases oo with
                | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
                | some xo => cases xo with
                  | openedLin _ v =>
                    dsimp only; split_ifs <;>
                      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
                  | _ => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
              | _ => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
        have hNoAbOp : ∀ o : Option Bool,
            (o.map (HComAndOutput.openedLin lx) == some .aborted) = false :=
          fun o => by cases o <;> rfl
        by_cases hAb2 : (!rBank.openDelivered lx && rBank.aborted) = true
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAb2
          refine senderStep_pure_pointwise
            (by simp only [simComp, hg, MajGate.dst, hAb1F', Bool.false_eq_true, ↓reduceIte]
                simp only [lx, hAb2.1, hAb2.2, Bool.not_false, Bool.and_self, ↓reduceIte]
                exact runWith_sender_abort sender otId)
            (hTr _) fun τ => by
              rw [hRunXor τ]; simp [hAb2.1, hAb2.2, realOf_sender_abort hs otId τ]
        · have hAb2F : (!rBank.openDelivered lx && rBank.aborted) = false :=
            Bool.eq_false_iff.mpr hAb2
          have hOoNeAb : ((if rBank.openDelivered lx then (rBank.opened lx).map
              (HComAndOutput.openedLin lx)
              else if rBank.aborted then some .aborted else none) == some .aborted) = false := by
            cases h1 : rBank.openDelivered lx <;> cases h2 : rBank.aborted <;> simp_all []
          by_cases hDel : (rBank.comDelivered dstSlot && rBank.openDelivered lx) = true
          · simp only [Bool.and_eq_true] at hDel
            cases hv : rBank.opened lx with
            | none =>
              refine senderStep_pure_pointwise
                (by simp only [simComp, hg, dstSlot, lx,
                  ↓reduceIte, hDel.1, hDel.2, Bool.and_self, hv]; rfl)
                (hTr _) fun τ => by rw [hRunXor τ]; simp [hDel.1, hDel.2, hv]
            | some v =>
              by_cases hEq : (v == const) = true
              · let next := if g + 1 < circ.gates.length then SimSenderPhase.verifyCirc d (g + 1)
                  else .waitD d
                refine senderStep_pure_pointwise
                  (by simp only [simComp, hg, dstSlot, lx,
                    ↓reduceIte, hDel.1, hDel.2, Bool.and_self, hv, hEq]; rfl)
                  (hTr _) fun τ => ?_
                rw [hRunXor τ]
                simp only [hOoNeAb, Bool.false_eq_true, ↓reduceIte]
                simp only [hDel.1, hDel.2, hv, Option.map_some, hEq, ↓reduceIte]
                have hPhEq := realOf_sender_sameTrack (C := C) (cap := cap) (otCap := otCap) (κ :=
                    κ)
                  (sim := sim) (ideal := ideal) (track := track) (sender := sender) (otId := otId)
                  next τ
                rw [hPhEq]; congr 1; congr 1; congr 1; congr 1
                simp only [realSenderPhase, hs, ↓reduceIte, ComOTSimState.setSender,
                  Function.update_self, next]
                by_cases hlt : g + 1 < circ.gates.length <;> (simp only [hlt, ↓reduceIte]; rfl)
              · have hEqF : (v == const) = false := Bool.eq_false_iff.mpr hEq
                have hAb2F' : (!rBank.openDelivered (circXorList (cap κ) κ otId dst srcs) &&
                    rBank.aborted) = false := hAb2F
                have hDel1 : rBank.comDelivered (majWireSlot (cap κ) κ otId dst) = true := hDel.1
                have hDel2 : rBank.openDelivered (circXorList (cap κ) κ otId dst srcs) = true :=
                    hDel.2
                have hv' : rBank.opened (circXorList (cap κ) κ otId dst srcs) = some v := hv
                refine senderStep_pure_pointwise
                  (by simp only [simComp, hg, MajGate.dst, hAb1F', Bool.false_eq_true, ↓reduceIte]
                      simp only [hAb2F', Bool.false_eq_true, ↓reduceIte]
                      simp only [hDel1, hDel2, Bool.and_self, hv', hEqF,
                        Bool.false_eq_true, ↓reduceIte]
                      exact runWith_sender_abort sender otId)
                  (hTr _) fun τ => by
                    rw [hRunXor τ]
                    simp only [hOoNeAb, Bool.false_eq_true, ↓reduceIte]
                    simp only [hDel.1, hDel.2, hv, Option.map_some, hEqF,
                      Bool.false_eq_true, ↓reduceIte, realOf_sender_abort hs otId τ]
          · have hDelF : (rBank.comDelivered dstSlot && rBank.openDelivered lx) = false :=
              Bool.eq_false_iff.mpr hDel
            refine senderStep_pure_pointwise
              (by simp only [simComp, hg, dstSlot, hAb1F, lx, hAb2F, hDelF, Bool.false_eq_true,
                ↓reduceIte, ProbOracleComp.runWith_pure]; rfl)
              (hTr _) fun τ => ?_
            rw [hRunXor τ]; simp only [hOoNeAb, Bool.false_eq_true, ↓reduceIte]
            cases h1 : rBank.comDelivered dstSlot <;> cases h2 : rBank.openDelivered lx <;>
              cases h3 : rBank.aborted <;> simp_all
      | and dst a b =>
        let sa := majWireSlot (cap κ) κ otId a
        let sb := majWireSlot (cap κ) κ otId b
        have hAb1F' : (!rBank.comDelivered (majWireSlot (cap κ) κ otId dst) && rBank.aborted) =
            false := hAb1F
        have hAndQ : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput sender
            (.queryAnd sa sb dstSlot) =
            ((sim.simHCom.stepInput sender (.queryAnd sa sb dstSlot)).1,
             (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := fun τ => by
          have hQ := realBank_sender_query_eq (C := C) (cap := cap) (otCap := otCap) (κ := κ)
            (sim := sim) (ideal := ideal) (track := track) (sender := sender) τ
          have hS2 : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput sender
              (.queryAnd sa sb dstSlot)).2 =
                (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom := by
            simp only [HComAndState.stepInput]
            cases ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank (1 -
              sender)).aborted <;>
              cases (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andSlots (1 - sender)
                dstSlot <;>
              simp [apply_ite Prod.snd]
          refine Prod.ext ?_ hS2
          simp only [HComAndState.stepInput, hQ.2.2.1, hQ.2.2.2.2 dstSlot (Nat.le_of_not_lt hDstGe)]
          cases sim.simHCom.andSlots (1 - sender) dstSlot <;> simp only [apply_ite Prod.fst]
        have hComQ_a : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput sender
            (.queryCommit (majWireSlot (cap κ) κ otId dst)) =
            (if rBank.comDelivered dstSlot then some (.committed dstSlot)
             else if rBank.aborted then some .aborted else none,
             (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := hComQ
        have hAndQ_a : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput sender
            (.queryAnd (majWireSlot (cap κ) κ otId a) (majWireSlot (cap κ) κ otId b)
              (majWireSlot (cap κ) κ otId dst)) =
            ((sim.simHCom.stepInput sender (.queryAnd sa sb dstSlot)).1,
             (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := hAndQ
        have hRunAnd : ∀ τ,
            let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
            let rd := realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
              (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)
            let oc := if rBank.comDelivered dstSlot then some (HComAndOutput.committed dstSlot)
              else if rBank.aborted then some .aborted else none
            let oa := (sim.simHCom.stepInput sender (.queryAnd sa sb dstSlot)).1
            (ProbOracleComp.runWith (realSubOracle C)
                (handleSenderStep (cap κ) κ sender otId real.hyb)
                (real.hcom, real.fot)).map (fun ((rOut, hyb'), (hcom', fot')) =>
              ((.inr (.inl rOut) : RoutedNetR ComOTOutput ComOTFullNetR),
                packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
            PMF.pure ((.inr (.inl .ack) : RoutedNetR ComOTOutput ComOTFullNetR),
              packReal cap otCap κ C
                (if oa == some .aborted then
                  { real with hyb := real.hyb.setSender sender otId .aborted }
                else if oc == some (.committed dstSlot) &&
                    oa == some (.andVerified r sa sb dstSlot) then
                  let next := if g + 1 < circ.gates.length then SenderOTPhase.verifyCirc rd (g + 1)
                    else .waitD rd
                  { real with hyb := real.hyb.setSender sender otId next }
                else real)) := by
          intro τ real rd oc oa
          have hPh : real.hyb.senderPhase sender otId = .verifyCirc rd g := by
            simp [real, realOf, realSenderPhase, hs, hph, rd]
          have hComQ_a' : real.hcom.stepInput sender (.queryCommit (majWireSlot (cap κ) κ otId
              dst)) =
              (oc, real.hcom) := hComQ_a τ
          have hAndQ_a' : real.hcom.stepInput sender
              (.queryAnd (majWireSlot (cap κ) κ otId a) (majWireSlot (cap κ) κ otId b)
                (majWireSlot (cap κ) κ otId dst)) = (oa, real.hcom) := hAndQ_a τ
          have hOcNeAb' : (oc == some .aborted) = false := hOcNeAb
          simp only [handleSenderStep, hPh, hg', MajGate.dst, ProbOracleComp.runWith_bind,
            realSubOracle_qHCom hs, hComQ_a', hOcNeAb', Bool.false_eq_true, ↓reduceIte,
            hAndQ_a', PMF.pure_bind]
          dsimp only [r, sa, sb, dstSlot, circ]
          simp only [MajGate.dst]
          by_cases h1 : (oa == some .aborted) = true
          · simp only [h1, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (oc == some (.committed (majWireSlot (cap κ) κ otId dst)) &&
                oa == some (.andVerified (1 - sender) (majWireSlot (cap κ) κ otId a)
                  (majWireSlot (cap κ) κ otId b) (majWireSlot (cap κ) κ otId dst))) = true
            · simp only [h2, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
            · simp only [h2, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
                PMF.pure_map]
        cases hAndSlot : sim.simHCom.andSlots r dstSlot with
        | verified a' b' =>
          have hAndSlot' : sim.simHCom.andSlots r (majWireSlot (cap κ) κ otId dst) =
              .verified a' b' := hAndSlot
          by_cases hM : (decide (a' = sa) && decide (b' = sb)) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
            rcases hM with ⟨rfl, rfl⟩
            by_cases hCD : rBank.comDelivered dstSlot = true
            · let next := if g + 1 < circ.gates.length then SimSenderPhase.verifyCirc d (g + 1)
                else .waitD d
              refine senderStep_pure_pointwise
                (by simp only [simComp, hg, dstSlot, ↓reduceIte,
                  sa, sb, hAndSlot, decide_true, Bool.and_self, hCD]; rfl)
                (hTr _) fun τ => ?_
              rw [hRunAnd τ]
              have hOa : (sim.simHCom.stepInput sender (.queryAnd sa sb dstSlot)).1 =
                  some (.andVerified r sa sb dstSlot) := by
                simp [HComAndState.stepInput, r, hAndSlot]
              have hOaNe : (some (HComAndOutput.andVerified r sa sb dstSlot) == some .aborted) =
                  false := rfl
              simp only [hOa, hOaNe, Bool.false_eq_true, hCD, ↓reduceIte, beq_self_eq_true,
                Bool.and_self]
              have hPhEq := realOf_sender_sameTrack (C := C) (cap := cap) (otCap := otCap) (κ := κ)
                (sim := sim) (ideal := ideal) (track := track) (sender := sender) (otId := otId)
                next τ
              rw [hPhEq]; congr 1; congr 1; congr 1; congr 1
              simp only [realSenderPhase, hs, ↓reduceIte, ComOTSimState.setSender,
                Function.update_self, next]
              by_cases hlt : g + 1 < circ.gates.length <;> (simp only [hlt, ↓reduceIte]; rfl)
            · have hCDF : rBank.comDelivered dstSlot = false := Bool.eq_false_iff.mpr hCD
              have hCDF' : rBank.comDelivered (majWireSlot (cap κ) κ otId dst) = false := hCDF
              refine senderStep_pure_pointwise
                (by simp only [simComp, hg, MajGate.dst, hAb1F', Bool.false_eq_true, ↓reduceIte]
                    simp only [sa, sb, hAndSlot', decide_true, Bool.and_self, hCDF',
                      Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]; rfl)
                (hTr _) fun τ => ?_
              rw [hRunAnd τ]
              have hOa : (sim.simHCom.stepInput sender (.queryAnd sa sb dstSlot)).1 =
                  some (.andVerified r sa sb dstSlot) := by
                simp [HComAndState.stepInput, r, hAndSlot]
              have hAbBank : rBank.aborted = false := by cases h : rBank.aborted <;> simp_all
              simp [hOa, hCDF, hAbBank]
          · have hMF : (decide (a' = sa) && decide (b' = sb)) = false := Bool.eq_false_iff.mpr hM
            have hOa : (sim.simHCom.stepInput sender (.queryAnd sa sb dstSlot)).1 =
                if rBank.aborted then some .aborted else none := by
              have hNe : ¬(a' = sa ∧ b' = sb) := by
                intro ⟨h1, h2⟩; apply hM; simp [h1, h2]
              simp [HComAndState.stepInput, r, rBank, hAndSlot, hNe]; split_ifs <;> rfl
            by_cases hAbR : rBank.aborted = true
            · refine senderStep_pure_pointwise
                (by simp only [simComp, hg, MajGate.dst, hAb1F', Bool.false_eq_true, ↓reduceIte]
                    simp only [sa, sb, hAndSlot', hMF, Bool.false_eq_true, ↓reduceIte, hAbR]
                    exact runWith_sender_abort sender otId)
                (hTr _) fun τ => by
                  rw [hRunAnd τ]; simp [hOa, hAbR, realOf_sender_abort hs otId τ]
            · have hAbRF : rBank.aborted = false := Bool.eq_false_iff.mpr hAbR
              refine senderStep_pure_pointwise
                (by simp only [simComp, hg, MajGate.dst, hAb1F', Bool.false_eq_true, ↓reduceIte]
                    simp only [sa, sb, hAndSlot', hMF, hAbRF, Bool.false_eq_true, ↓reduceIte,
                      ProbOracleComp.runWith_pure]; rfl)
                (hTr _) fun τ => by rw [hRunAnd τ]; simp [hOa, hAbRF]
        | aborted =>
          have hAndSlot' : sim.simHCom.andSlots r (majWireSlot (cap κ) κ otId dst) = .aborted :=
            hAndSlot
          have hOa : (sim.simHCom.stepInput sender (.queryAnd sa sb dstSlot)).1 =
              some .aborted := by
            simp [HComAndState.stepInput, r, hAndSlot]
          refine senderStep_pure_pointwise
            (by simp only [simComp, hg, MajGate.dst, hAb1F', Bool.false_eq_true, ↓reduceIte]
                simp only [hAndSlot']
                exact runWith_sender_abort sender otId)
            (hTr _) fun τ => by
              rw [hRunAnd τ]; simp [hOa, realOf_sender_abort hs otId τ]
        | idle | pending _ _ =>
          have hOa : (sim.simHCom.stepInput sender (.queryAnd sa sb dstSlot)).1 =
              if rBank.aborted then some .aborted else none := by
            simp [HComAndState.stepInput, r, rBank, hAndSlot]
          simp only [dstSlot, MajGate.dst] at hAndSlot
          cases hAbR : rBank.aborted with
          | true =>
            refine senderStep_pure_pointwise
              (by simp only [simComp, hg, MajGate.dst, hAb1F', Bool.false_eq_true, ↓reduceIte]
                  simp only [hAndSlot, hAbR, ↓reduceIte]; exact runWith_sender_abort sender otId)
              (hTr _) fun τ => by rw [hRunAnd τ]; simp [hOa, hAbR, realOf_sender_abort hs otId τ]
          | false =>
            refine senderStep_pure_pointwise
              (by simp only [simComp, hg, MajGate.dst, hAb1F', Bool.false_eq_true, ↓reduceIte]
                  simp only [hAndSlot, hAbR, Bool.false_eq_true, ↓reduceIte,
                    ProbOracleComp.runWith_pure]; rfl)
              (hTr _) fun τ => by rw [hRunAnd τ]; simp [hOa, hAbR]

private theorem midKernel_senderStep_waitFinal {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (_hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    {otId : ℕ} (_hot : otId < otCap κ) {d : SimSenderData} {slotC : ℕ} {e0 e1 : Bool}
    (hph : sim.simSender sender otId = .waitFinal d slotC e0 e1) :
    let lf := finalCheckList (cap κ) κ otId d.slotOut slotC e0 e1
    let rBank := sim.simHCom.hcom.bank (1 - sender)
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) :=
      if (!rBank.comDelivered d.slotOut && rBank.aborted) ||
          (!rBank.openDelivered lf && rBank.aborted) then do
        let _ ← queryNet (.inr (.abortOT sender otId sender))
        return (.ack, sim.setSender sender otId .aborted)
      else if rBank.comDelivered d.slotOut && rBank.openDelivered lf then
        match rBank.opened lf with
        | some v =>
          if v == e0 then do
            let _ ← queryNet (.inr (.deliverSendOT sender otId))
            return (.ack, sim.setSender sender otId (.done slotC d.slotOut))
          else do
            let _ ← queryNet (.inr (.abortOT sender otId sender))
            return (.ack, sim.setSender sender otId .aborted)
        | none => return (.ack, sim)
      else return (.ack, sim)
    (PMF.uniformOfFintype (FullTape (otCap κ) κ)).bind (fun τ =>
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      (ProbOracleComp.runWith (realSubOracle C)
          (handleSenderStep (cap κ) κ sender otId real.hyb)
          (real.hcom, real.fot)).map fun ((r, hyb'), (hcom', fot')) =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C ⟨hyb', hcom', fot'⟩)) =
    (ProbOracleComp.runWith (idealPureOracle C) simComp ideal).bind fun ((r, s'), id') =>
      let tr' := updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.senderStep sender otId))) sim s' track
      (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
        ((.inr (.inl r) : RoutedNetR ComOTOutput ComOTFullNetR),
          packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ s' id' tr' τ)) := by
  intro lf rBank simComp
  have hLfNU : lf.all (· < cap κ) = false := by
    simp only [lf, finalCheckList, List.all_cons, Bool.and_eq_false_iff]
    right; left; unfold majWireSlot zSlot circWireSlot otBase; split_ifs <;> simp <;> omega
  refine senderStep_checkComOpen hs hLfNU
    (fun s' => by simp [updateTrack, updateTrackSenderStep, hph, MidTrack.set_self_eq])
    (fun τ => by
      dsimp only
      have hPh : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hyb.senderPhase sender otId =
          .waitFinal (realSenderData C (cap κ) κ sender otId sim ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) slotC e0 e1 := by
        simp [realOf, realSenderPhase, hs, hph]
      simp only [handleSenderStep, hPh, realSenderData]; rfl)
    fun _ _ _ => ?_
  have hM := ideal_deliverSendOT_meta ideal sender otId
  refine ⟨sim.setSender sender otId (.done slotC d.slotOut),
    (ideal.stepBackdoor (.deliverSendOT sender otId)).2, ?_, fun τ => ?_⟩
  · simp only [ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
    simp [idealPureOracle, routedPure_inr, ProbOracleComp.runWith_pure]
  · have hPhEq := realOf_sender_phase_only (C := C) (cap := cap) (otCap := otCap) (κ := κ)
      (sim := sim) (ideal := ideal)
      (ideal' := (ideal.stepBackdoor (.deliverSendOT sender otId)).2)
      (track := track) (track' := track) (sender := sender) (otId := otId)
      (.done slotC d.slotOut) hM.1 hM.2
      (fun _ _ _ => rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun _ r b => effA_congr rfl (fun _ => rfl)
        (fun _ br => by unfold targetE; rw [hM.1, (hM.2 sender otId).1]) rfl r b)
      (fun _ _ => rfl) τ
    simpa [realSenderPhase, hs, ComOTSimState.setSender] using hPhEq.symm

/-! ### Exact `midKernel` intertwining for `deliverCoinR` -/

private theorem midKernel_step_deliverCoinR (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (otId : ℕ) (bit : Bool) (sim : ComOTSimState) (ideal : ComOTState)
    (track : MidTrack) (hInv : GoodInv C cap otCap κ sim ideal track) :
    (midKernel cap otCap κ C (.good sim ideal track)).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle (.inr (.inr (.outer (.deliverCoinR sender otId
            bit))))).run s₁)) =
      (Machine.closeEval (((midMachine cap otCap κ C).handle
          (.inr (.inr (.outer (.deliverCoinR sender otId bit))))).run (.good sim ideal track))).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  refine midKernel_outer_party_dispatch (.deliverCoinR sender otId bit) sender sender otId
    (.good sim ideal track) hInv
    (handleDeliverCoinR C κ sender otId bit)
    (simHandleDeliverCoinR C (otCap κ) κ sender otId bit)
    (fun _ => rfl) (fun _ => rfl)
    (fun sim track hs => by simp [updateTrack, hs])
    fun sim ideal track hInv hs s1 hSyncRun hInv1 _ _ _ => ?_
  simp only [simHandleDeliverCoinR, ProbOracleComp.runWith_bind, hSyncRun, PMF.pure_bind]
  have hTrSync : ∀ s', updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.deliverCoinR sender otId bit))) sim s' track =
      updateTrack C (cap κ) (otCap κ) κ
      (.inr (.outer (.deliverCoinR sender otId bit))) s1 s' track := fun s' =>
    updateTrack_simSyncOT_eq hInv hSyncRun (.deliverCoinR sender otId bit)
      (Or.inr (Or.inl ⟨bit, rfl⟩))
  cases hph : s1.simSender sender otId with
  | waitCoinR d idx =>
    have hot : otId < otCap κ := by
      by_contra hge
      have ho := (hInv1.outOfRangeIdle sender otId (by omega)).1
      rw [hph] at ho; cases ho
    have hS0 := hInv1.senderSlot sender hs otId hot
    have hAl1 : (track sender otId).sOpenedAlign = 1 := by simpa [hph] using hS0.sOpenedAlignEq
    have hEF : (track sender otId).sOpenedE = false := by simpa [hph] using hS0.sOpenedEEq
    by_cases hAuth : (if (1 - sender) ∈ C then true
        else s1.simSentCoinR sender otId idx == some bit) = true
    · let d' : SimSenderData := { d with cRBits := Function.update d.cRBits idx bit }
      let next := if idx + 1 < numPairs κ then SimSenderPhase.waitCoinR d' (idx + 1)
        else .coinOpen d' 0
      let tr1 : SlotTrack :=
        { track sender otId with sCR := Function.update (track sender otId).sCR idx bit }
      let track' := track.set sender otId tr1
      simp only [hAuth, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind,
        ← PMF.bind_pure_comp, Function.comp_def]
      have hTrEq : updateTrack C (cap κ) (otCap κ) κ
          (.inr (.outer (.deliverCoinR sender otId bit))) sim
          (s1.setSender sender otId next) track = track' := by
        rw [hTrSync]; simp [updateTrack, hs, hot, hph, hAuth, track', tr1]
      rw [hTrEq]; congr 1; funext τ
      have hPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderPhase sender otId =
          .waitCoinR (realSenderData C (cap κ) κ sender otId s1 ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) idx := by
        simp [realOf, realSenderPhase, hs, hph]
      have hCR : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.sentCoinR =
          s1.simSentCoinR := rfl
      simp only [handleDeliverCoinR, hPh, hCR, hAuth, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_bind]
      have hDEq := realSenderData_congr_beforeAlign (C := C) (c := cap κ) (κ := κ)
        (sender := sender) (otId := otId) (sim := s1) (ideal := ideal)
        (tr := track sender otId) (tr' := track' sender otId) (st := getSlotTape τ sender otId)
        (d := d) (d' := d') (next := next) hAl1 hEF (by simp [track', MidTrack.set, tr1, hAl1])
        (by simp [track', MidTrack.set, tr1, hEF]) (by simp [track', MidTrack.set, tr1])
        (by simp [track', MidTrack.set, tr1]) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hStep := realOf_sender_beforeAlign_step (C := C) (cap := cap) (otCap := otCap)
        next tr1 hAl1 hEF ⟨hAl1, hEF, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        τ (let rd' := { realSenderData C (cap κ) κ sender otId s1 ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numPairs κ) with
          cRBits := Function.update (realSenderData C (cap κ) κ sender otId s1 ideal
            (track sender otId) (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)).cRBits
            idx bit }
         if idx + 1 < numPairs κ then .waitCoinR rd' (idx + 1) else .coinOpen rd' 0)
        (by simp only [realSenderPhase, hs, ↓reduceIte, ComOTSimState.setSender,
              Function.update_self, next]
            by_cases h1 : idx + 1 < numPairs κ <;> simp only [h1, ↓reduceIte]
            · exact congrArg (fun x => SenderOTPhase.waitCoinR x (idx + 1)) hDEq
            · exact congrArg (fun x => SenderOTPhase.coinOpen x 0) hDEq)
      exact congrArg (fun r => PMF.pure ((.inr (.inl .ack) :
        RoutedNetR ComOTOutput ComOTFullNetR), packReal cap otCap κ C r)) hStep
    · have hAuthF : (if (1 - sender) ∈ C then true
          else s1.simSentCoinR sender otId idx == some bit) = false := Bool.eq_false_iff.mpr hAuth
      simp only [hAuthF, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
      have hTrEq : updateTrack C (cap κ) (otCap κ) κ
          (.inr (.outer (.deliverCoinR sender otId bit))) sim s1 track = track := by
        rw [hTrSync]; simp [updateTrack, hs, hot, hph, hAuthF]
      rw [hTrEq]; congr 1; funext τ
      have hPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderPhase sender otId =
          .waitCoinR (realSenderData C (cap κ) κ sender otId s1 ideal (track sender otId)
            (getSlotTape τ sender otId) d (numRots κ) (numPairs κ)) idx := by
        simp [realOf, realSenderPhase, hs, hph]
      have hCR : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.sentCoinR =
          s1.simSentCoinR := rfl
      simp [handleDeliverCoinR, hPh, hCR, hAuthF, ProbOracleComp.runWith_pure]
  | _ =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
    have hTrEq : updateTrack C (cap κ) (otCap κ) κ
        (.inr (.outer (.deliverCoinR sender otId bit))) sim s1 track = track := by
      rw [hTrSync]; simp [updateTrack, hph]
    rw [hTrEq]; congr 1; funext τ
    have hNotW : ∀ rd idx,
        (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderPhase sender otId ≠
          .waitCoinR rd idx := fun rd idx h => by
      cases hsub : (ideal.otSlots sender otId).senderSub <;>
        simp [realOf, realSenderPhase, hs, hph, hsub] at h
    simp only [handleDeliverCoinR]
    cases hRPh : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hyb.senderPhase sender otId with
    | waitCoinR rd idx => exact (hNotW rd idx hRPh).elim
    | _ => simp [ProbOracleComp.runWith_pure]

end Cslib.Crypto.Protocols.UC
