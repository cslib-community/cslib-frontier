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
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantSub
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Base

/-!
# Hop 1 (`comOTProtocol` ↔ `midMachine`): Slot-`0` (`fHComAnd`) Subroutine Intertwining

Proves exact `0`-error single-step `midKernel` intertwining on all slot-`0` (`fHComAnd`)
subroutine network queries (`midKernel_step_sub_hcom`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

private theorem realOf_hcomSub_corruptInput {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {i : Fin 2} (hi : i ∈ C)
    (cmd : HComAndInput) :
    ∃ r sim' ideal',
      ProbOracleComp.runWith (idealPureOracle C)
          (simHandleHComSub C (cap κ) (.inl (i, cmd)) sim) ideal =
        PMF.pure ((r, sim'), ideal') ∧
      ∀ τ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        let res := real.hcom.stepInput i cmd
        r = .inl res.1 ∧
          realOf C (cap κ) (otCap κ) κ sim' ideal' track τ = { real with hcom := res.2 } := by
  have hStepI : ∀ τ, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank i =
      sim.simHCom.hcom.bank i := fun τ => by simp [realOf, realBank, hi]
  cases cmd with
  | commit id b =>
    let resS := sim.simHCom.stepInput i (.commit id b)
    let sim' : ComOTSimState := { sim with simHCom := resS.2 }
    let ideal' := if id < cap κ then (ideal.stepInput i (.commit id b)).2 else ideal
    refine ⟨.inl resS.1, sim', ideal', ?_, fun τ => ?_⟩
    · simp only [simHandleHComSub, hi, not_true_eq_false, ↓reduceIte]
      by_cases hid : id < cap κ
      · simp only [hid, ↓reduceIte, ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
        simp [idealPureOracle, routedPure_inl, hi, ProbOracleComp.runWith_pure, sim', ideal', hid,
          resS]
      · simp [hid, ProbOracleComp.runWith_pure, sim', ideal', resS]
    · dsimp only
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      have hRealC : real.hcom.stepInput i (.commit id b) =
          (resS.1, { real.hcom with
            hcom := { bank := Function.update real.hcom.hcom.bank i (resS.2.hcom.bank i) } }) := by
        simp [real, resS, HComAndState.stepInput, HCom2State.stepInput, hStepI τ]
      refine ⟨by rw [hRealC], ?_⟩
      change realOf C (cap κ) (otCap κ) κ sim' ideal' track τ =
        { real with hcom := (real.hcom.stepInput i (.commit id b)).2 }
      rw [hRealC]
      have hIdHon : ∀ p ∉ C,
          ideal'.hcomAnd.hcom.bank p = ideal.hcomAnd.hcom.bank p := fun p hp => by
        have hne : p ≠ i := fun h => hp (h ▸ hi)
        by_cases hid : id < cap κ <;>
          simp [ideal', hid, ComOTState.stepInput, ComOTState.stepHComAnd,
          HComAndState.stepInput, HCom2State.stepInput, Function.update_of_ne hne]
      have hSimHon : ∀ p ∉ C, sim'.simHCom.hcom.bank p = sim.simHCom.hcom.bank p := fun p hp => by
        have hne : p ≠ i := fun h => hp (h ▸ hi)
        simp [sim', resS, HComAndState.stepInput, HCom2State.stepInput, Function.update_of_ne hne]
      have hParts := realOf_parts_of_hcom_eq (sim₂ := sim') (ideal₂ := ideal') hInv rfl rfl rfl rfl
        rfl (by by_cases hid : id < cap κ <;> simp [ideal', hid, ComOTState.stepInput,
          ComOTState.stepHComAnd]) (fun p hp j _ => by rw [hIdHon p hp])
        (fun s hs ot hot hPast => by
          by_cases h1 : 1 - s = i
          · rw [h1]; have hu := corruptRecv_uSlot_isSome hInv hs (h1 ▸ hi) hot hPast
            rw [h1] at hu
            dsimp only [sim', resS, HComAndState.stepInput, HCom2State.stepInput,
              HComState.stepSender]
            rw [Function.update_self]; split_ifs with hF
            · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hF
              exact Function.update_of_ne (fun h => by subst h; simp [hF.2] at hu) _ _
            · rfl
          · simp [sim', resS, HComAndState.stepInput, HCom2State.stepInput,
              Function.update_of_ne h1])
        τ
      refine realOf_hcom_eq_of_parts hParts.1 hParts.2.1 (fun q => ?_) (fun q d' => ?_)
      · by_cases hqi : q = i
        · subst hqi; simp [realBank, hi, sim']
        · change realBank C (cap κ) (otCap κ) κ sim' ideal' track τ q =
            Function.update real.hcom.hcom.bank i (resS.2.hcom.bank i) q
          rw [Function.update_of_ne hqi]; dsimp only [real, realOf]; unfold realBank
          by_cases hqC : q ∈ C
          · simp [hqC, sim', resS, HComAndState.stepInput, HCom2State.stepInput,
              Function.update_of_ne hqi]
          · simp only [hqC, ↓reduceIte, hSimHon q hqC, hIdHon q hqC, HComState.mk.injEq, true_and,
              and_true]
            funext j; by_cases hj : j < cap κ
            · simp [hj]
            · simp only [hj, ↓reduceIte]
              cases hs : (sim.simHCom.hcom.bank q).bits j
              · rfl
              · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
                exact hParts.2.2 q hqC j (by omega) ((hInv.bankRel q).simBitsLt j (by simp [hs]))
      · have hIdA : ideal'.hcomAnd.andSlots = ideal.hcomAnd.andSlots := by
          by_cases hid : id < cap κ <;> simp [ideal', hid, ComOTState.stepInput,
            ComOTState.stepHComAnd, HComAndState.stepInput]
        have hSimA : sim'.simHCom.andSlots = sim.simHCom.andSlots := by
          simp [sim', resS, HComAndState.stepInput]
        simp [real, realOf, hIdA, hSimA]
  | openLin ids =>
    let resS := sim.simHCom.stepInput i (.openLin ids)
    let sim' : ComOTSimState := { sim with simHCom := resS.2 }
    let ideal' := if ids.all (· < cap κ) then (ideal.stepInput i (.openLin ids)).2 else ideal
    refine ⟨.inl resS.1, sim', ideal', ?_, fun τ => ?_⟩
    · simp only [simHandleHComSub, hi, not_true_eq_false, ↓reduceIte]
      by_cases hids : ids.all (· < cap κ) = true
      · simp only [hids, ↓reduceIte, ProbOracleComp.runWith_bind]
        erw [ProbOracleComp.runWith_query]
        simp only [idealPureOracle, routedPure_inl, hi, PMF.pure_bind, ProbOracleComp.runWith_pure,
          sim', ideal', hids, ↓reduceIte, resS]
      · simp [hids, ProbOracleComp.runWith_pure, sim', ideal', resS]
    · dsimp only
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      have hRealC : real.hcom.stepInput i (.openLin ids) =
          (resS.1, { real.hcom with
            hcom := { bank := Function.update real.hcom.hcom.bank i (resS.2.hcom.bank i) } }) := by
        simp [real, resS, HComAndState.stepInput, HCom2State.stepInput, hStepI τ]
      refine ⟨by rw [hRealC], ?_⟩
      change realOf C (cap κ) (otCap κ) κ sim' ideal' track τ =
        { real with hcom := (real.hcom.stepInput i (.openLin ids)).2 }
      rw [hRealC]
      have hIdHon : ∀ p ∉ C,
          ideal'.hcomAnd.hcom.bank p = ideal.hcomAnd.hcom.bank p := fun p hp => by
        have hne : p ≠ i := fun h => hp (h ▸ hi)
        by_cases hids : ids.all (· < cap κ) = true <;>
          simp [ideal', hids, ComOTState.stepInput, ComOTState.stepHComAnd,
            HComAndState.stepInput, HCom2State.stepInput, Function.update_of_ne hne]
      have hSimBits : ∀ q, (sim'.simHCom.hcom.bank q).bits = (sim.simHCom.hcom.bank q).bits := by
        intro q; by_cases hqi : q = i
        · subst hqi; simp only [sim', resS, HComAndState.stepInput, HCom2State.stepInput,
            HComState.stepSender, Function.update_self]; split_ifs <;> rfl
        · simp [sim', resS, HComAndState.stepInput, HCom2State.stepInput, Function.update_of_ne hqi]
      have hParts := realOf_parts_of_hcom_eq (sim₂ := sim') (ideal₂ := ideal') hInv rfl rfl rfl rfl
        rfl (by by_cases hids : ids.all (· < cap κ) = true <;> simp [ideal', hids,
          ComOTState.stepInput, ComOTState.stepHComAnd]) (fun p hp j _ => by rw [hIdHon p hp])
        (fun s _ ot _ _ => congrFun (hSimBits (1 - s)) _) τ
      refine realOf_hcom_eq_of_parts hParts.1 hParts.2.1 (fun q => ?_) (fun q d' => ?_)
      · by_cases hqi : q = i
        · subst hqi; simp [realBank, hi, sim']
        · change realBank C (cap κ) (otCap κ) κ sim' ideal' track τ q =
            Function.update real.hcom.hcom.bank i (resS.2.hcom.bank i) q
          rw [Function.update_of_ne hqi]; dsimp only [real, realOf]; unfold realBank
          have hSimQ : sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q := by
            simp [sim', resS, HComAndState.stepInput, HCom2State.stepInput,
              Function.update_of_ne hqi]
          by_cases hqC : q ∈ C
          · simp [hqC, hSimQ]
          · simp only [hqC, ↓reduceIte, hSimQ, hIdHon q hqC, HComState.mk.injEq, true_and, and_true]
            funext j; by_cases hj : j < cap κ
            · simp [hj]
            · simp only [hj, ↓reduceIte]
              cases hs : (sim.simHCom.hcom.bank q).bits j
              · rfl
              · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
                exact hParts.2.2 q hqC j (by omega) ((hInv.bankRel q).simBitsLt j (by simp [hs]))
      · have hIdA : ideal'.hcomAnd.andSlots = ideal.hcomAnd.andSlots := by
          by_cases hids : ids.all (· < cap κ) = true <;> simp [ideal', hids, ComOTState.stepInput,
            ComOTState.stepHComAnd, HComAndState.stepInput]
        have hSimA : sim'.simHCom.andSlots = sim.simHCom.andSlots := by
          simp [sim', resS, HComAndState.stepInput]
        simp [real, realOf, hIdA, hSimA]
  | proveAnd idA idB idD =>
    let resS := sim.simHCom.stepInput i (.proveAnd idA idB idD)
    let sim' : ComOTSimState := { sim with simHCom := resS.2 }
    let fire := decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
      (sim.simHCom.andSlots i idD == .idle)
    let ideal' := if fire then (ideal.stepInput i (.proveAnd idA idB idD)).2 else ideal
    refine ⟨.inl resS.1, sim', ideal', ?_, fun τ => ?_⟩
    · simp only [simHandleHComSub, hi, not_true_eq_false, ↓reduceIte]
      by_cases hF : fire = true
      · change ProbOracleComp.runWith (idealPureOracle C)
          (if fire = true then _ else _) ideal = _
        rw [ite_eq_left hF]
        erw [ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
        simp only [idealPureOracle, routedPure_inl, hi, PMF.pure_bind, ProbOracleComp.runWith_pure,
          sim', ideal', hF, ↓reduceIte, resS]
      · change ProbOracleComp.runWith (idealPureOracle C)
          (if fire = true then _ else _) ideal = _
        rw [ite_eq_right hF]
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind,
          sim', ideal', ite_eq_right hF, resS]
    · dsimp only
      have hHCom : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andHolds i idA idB idD =
          sim.simHCom.andHolds i idA idB idD := by
        simp [HComAndState.andHolds, hStepI τ]
      have hSlot : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andSlots i idD =
          sim.simHCom.andSlots i idD := by simp [realOf, hi]
      have hRealP : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput i
          (.proveAnd idA idB idD) = (resS.1,
            if decide (sim.simHCom.andSlots i idD = .idle) &&
                sim.simHCom.andHolds i idA idB idD then
              (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.setAnd i idD (.pending idA idB)
            else (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := by
        simp only [resS, HComAndState.stepInput, hHCom, hSlot]; split_ifs <;> rfl
      refine ⟨by rw [hRealP], ?_⟩
      rw [hRealP]
      have hSimH : sim'.simHCom.hcom = sim.simHCom.hcom := by
        simp only [sim', resS, HComAndState.stepInput]; split_ifs <;> rfl
      have hIdH : ideal'.hcomAnd.hcom = ideal.hcomAnd.hcom := by
        by_cases hF : fire = true
        · simp only [ideal', hF, ↓reduceIte, ComOTState.stepInput, ComOTState.stepHComAnd,
            HComAndState.stepInput]; split_ifs <;> rfl
        · simp [ideal', hF]
      have hIdOT : ideal'.otSlots = ideal.otSlots := by
        by_cases hF : fire = true <;>
          simp [ideal', hF, ComOTState.stepInput, ComOTState.stepHComAnd]
      have hParts := realOf_parts_of_hcom_eq (sim₂ := sim') (ideal₂ := ideal') hInv rfl rfl rfl rfl
        rfl hIdOT (fun p _ j _ => by rw [hIdH]) (fun s _ ot _ _ => by rw [hSimH]) τ
      refine realOf_hcom_eq_of_parts hParts.1 hParts.2.1 (fun q => ?_) (fun q d' => ?_)
      · have hSetH : (if decide (sim.simHCom.andSlots i idD = .idle) &&
            sim.simHCom.andHolds i idA idB idD then
            (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.setAnd i idD (.pending idA idB)
            else (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom).hcom =
            (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom := by split_ifs <;> rfl
        rw [hSetH]; dsimp only [realOf]; unfold realBank
        by_cases hqC : q ∈ C
        · simp [hqC, hSimH]
        · simp only [hqC, ↓reduceIte, hSimH, hIdH, HComState.mk.injEq, true_and, and_true]
          funext j; by_cases hj : j < cap κ
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            cases hs : (sim.simHCom.hcom.bank q).bits j
            · rfl
            · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
              exact hParts.2.2 q hqC j (by omega) ((hInv.bankRel q).simBitsLt j (by simp [hs]))
      · have hIdHonA : ∀ q ∉ C, ideal'.hcomAnd.andSlots q = ideal.hcomAnd.andSlots q :=
          fun q hq => by
            have hne : q ≠ i := fun h => hq (h ▸ hi)
            by_cases hF : fire = true
            · simp only [ideal', hF, ↓reduceIte, ComOTState.stepInput, ComOTState.stepHComAnd,
                HComAndState.stepInput]; split_ifs <;> simp [HComAndState.setAnd, hne]
            · simp [ideal', hF]
        dsimp only [realOf]
        by_cases hq : q ∉ C ∧ d' < cap κ
        · have hne : q ≠ i := fun h => hq.1 (h ▸ hi)
          rw [ite_eq_left hq, hIdHonA q hq.1]
          split_ifs <;> simp [HComAndState.setAnd, hne, hq.1, hq.2]
        · rw [ite_eq_right hq]
          split_ifs with hCond
          · simp only [sim', resS, HComAndState.stepInput, hCond, ↓reduceIte,
              HComAndState.setAnd]
            by_cases hqi : q = i
            · subst hqi; rw [Function.update_self, Function.update_self]
              by_cases hdd : d' = idD
              · subst hdd; simp
              · simp [Function.update_of_ne hdd, hi]
            · simp [Function.update_of_ne hqi, hq]
          · simp [sim', resS, HComAndState.stepInput, hCond, hq]
  | queryCommit id =>
    let resS := sim.simHCom.stepInput i (.queryCommit id)
    refine ⟨.inl resS.1, sim, ideal, ?_, fun τ => ?_⟩
    · have hS2 : resS.2 = sim.simHCom := rfl
      simp [simHandleHComSub, hi, ProbOracleComp.runWith_pure, resS, hS2]
    · dsimp only
      have hEq : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput i
          (.queryCommit id) = (resS.1, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := by
        simp only [resS, HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
          realOf, realBank]
        split_ifs <;> rfl
      rw [hEq]; exact ⟨rfl, rfl⟩
  | queryOpen ids =>
    let resS := sim.simHCom.stepInput i (.queryOpen ids)
    refine ⟨.inl resS.1, sim, ideal, ?_, fun τ => ?_⟩
    · have hS2 : resS.2 = sim.simHCom := rfl
      simp [simHandleHComSub, hi, ProbOracleComp.runWith_pure, resS, hS2]
    · dsimp only
      have hEq : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput i
          (.queryOpen ids) = (resS.1, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := by
        simp only [resS, HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
          realOf, realBank]
        by_cases hp : (1 - i) ∈ C
        · simp [hp]
        · simp only [hp, ↓reduceIte]
          by_cases hDel : (sim.simHCom.hcom.bank (1 - i)).openDelivered ids = true
          · simp only [hDel, ↓reduceIte]
            by_cases hids : ids.all (· < cap κ) = true
            · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
                ((hInv.bankRel (1 - i)).openDelOpened ids hDel)
              have hIdv := (hInv.bankRel (1 - i)).honestOpenedSub hp ids v hids hv
              simp [hids, hv, hIdv]
            · simp [hids]
          · simp [hDel]
      rw [hEq]; exact ⟨rfl, rfl⟩
  | queryAnd idA idB idD =>
    let resS := sim.simHCom.stepInput i (.queryAnd idA idB idD)
    have hS2 : resS.2 = sim.simHCom := by
      simp only [resS, HComAndState.stepInput]
      cases (sim.simHCom.hcom.bank (1 - i)).aborted <;>
        cases sim.simHCom.andSlots (1 - i) idD <;> simp [apply_ite Prod.snd]
    refine ⟨.inl resS.1, sim, ideal, ?_, fun τ => ?_⟩
    · simp [simHandleHComSub, hi, ProbOracleComp.runWith_pure, resS, hS2]
    · dsimp only
      have hEq : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput i
          (.queryAnd idA idB idD) =
          (resS.1, (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom) := by
        have hAb : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.hcom.bank (1 -
            i)).aborted =
            (sim.simHCom.hcom.bank (1 - i)).aborted := by
          dsimp only [realOf]; unfold realBank; split_ifs <;> rfl
        have hSt2 : ((realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.stepInput i
            (.queryAnd idA idB idD)).2 = (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom := by
          simp only [HComAndState.stepInput]
          cases (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andSlots (1 - i) idD with
          | verified _ _ => dsimp only; split_ifs <;> rfl
          | idle | pending _ _ | aborted => rfl
        refine Prod.ext ?_ hSt2
        simp only [resS, HComAndState.stepInput, hAb]
        by_cases hlt : (1 - i) ∉ C ∧ idD < cap κ
        · have hRealA : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andSlots (1 - i) idD =
              ideal.hcomAnd.andSlots (1 - i) idD := by simp [realOf, hlt]
          rw [hRealA]
          obtain ⟨hVer, hAbr, _⟩ := (hInv.bankRel (1 - i)).honestAndUser hlt.1 idD hlt.2
          cases hId : ideal.hcomAnd.andSlots (1 - i) idD with
          | verified a b =>
            rw [(hVer a b).mpr hId]; dsimp only; split_ifs <;> rfl
          | aborted => rw [hAbr.mpr hId]
          | idle =>
            cases hSm : sim.simHCom.andSlots (1 - i) idD with
            | verified a b => rw [(hVer a b).mp hSm] at hId; cases hId
            | aborted => rw [hAbr.mp hSm] at hId; cases hId
            | idle | pending _ _ => rfl
          | pending a b =>
            cases hSm : sim.simHCom.andSlots (1 - i) idD with
            | verified a' b' => rw [(hVer a' b').mp hSm] at hId; cases hId
            | aborted => rw [hAbr.mp hSm] at hId; cases hId
            | idle | pending _ _ => rfl
        · have hRealA : (realOf C (cap κ) (otCap κ) κ sim ideal track τ).hcom.andSlots (1 - i) idD =
              sim.simHCom.andSlots (1 - i) idD := by simp [realOf, hlt]
          rw [hRealA]
          cases sim.simHCom.andSlots (1 - i) idD with
          | verified _ _ => dsimp only; split_ifs <;> rfl
          | idle | pending _ _ | aborted => rfl
      rw [hEq]; exact ⟨rfl, rfl⟩

private theorem realOf_hcomSub_backdoor_queryCommit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ}
    {κ : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (id : ℕ) :
    ∃ r sim' ideal',
      ProbOracleComp.runWith (idealPureOracle C)
          (simHandleHComSub C (cap κ) (.inr (.hcom ⟨p, .queryCommit id⟩)) sim) ideal =
        PMF.pure ((r, sim'), ideal') ∧
      ∀ τ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        let res := real.hcom.stepBackdoor (.hcom ⟨p, .queryCommit id⟩)
        r = .inr res.1 ∧
          realOf C (cap κ) (otCap κ) κ sim' ideal' track τ = { real with hcom := res.2 } := by
  obtain ⟨s1, hRun, _, hReal1, hSync⟩ := runWith_simSyncCommit_realOf hInv p id
  let resS := s1.simHCom.stepBackdoor (.hcom ⟨p, .queryCommit id⟩)
  have hS2 : resS.2 = s1.simHCom := by
    simp [resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  refine ⟨.inr resS.1, s1, ideal, ?_, fun τ => ?_⟩
  · simp [simHandleHComSub, hRun, resS, hS2]
  · dsimp only; rw [← hReal1 τ]
    have hBits : (((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank p).bits
        id).isSome =
          ((s1.simHCom.hcom.bank p).bits id).isSome := by
      dsimp only [realOf]; unfold realBank; by_cases hp : p ∈ C
      · simp [hp]
      · by_cases hid : id < cap κ
        · simp [hp, hid, hSync hid]
        · simp only [hp, hid, ↓reduceIte]; cases (s1.simHCom.hcom.bank p).bits id <;> rfl
    have hAb : ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank p).aborted =
        (s1.simHCom.hcom.bank p).aborted := by
      dsimp only [realOf]; unfold realBank; split_ifs <;> rfl
    have hEq : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
        (.hcom ⟨p, .queryCommit id⟩) =
        (resS.1, (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom) := by
      simp [resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
        hBits, hAb]
    rw [hEq]; exact ⟨rfl, rfl⟩

private theorem realOf_hcomSub_backdoor_queryOpen {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ}
    {κ : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (ids : List ℕ) :
    ∃ r sim' ideal',
      ProbOracleComp.runWith (idealPureOracle C)
          (simHandleHComSub C (cap κ) (.inr (.hcom ⟨p, .queryOpen ids⟩)) sim) ideal =
        PMF.pure ((r, sim'), ideal') ∧
      ∀ τ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        let res := real.hcom.stepBackdoor (.hcom ⟨p, .queryOpen ids⟩)
        r = .inr res.1 ∧
          realOf C (cap κ) (otCap κ) κ sim' ideal' track τ = { real with hcom := res.2 } := by
  obtain ⟨s1, hRun, hInv1, hReal1, hSync⟩ := runWith_simSyncOpen_realOf hInv p ids
  let resS := s1.simHCom.stepBackdoor (.hcom ⟨p, .queryOpen ids⟩)
  have hS2 : resS.2 = s1.simHCom := by
    simp [resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  refine ⟨.inr resS.1, s1, ideal, ?_, fun τ => ?_⟩
  · simp [simHandleHComSub, hRun, resS, hS2]
  · dsimp only; rw [← hReal1 τ]
    have hOp : ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank p).opened ids =
        (s1.simHCom.hcom.bank p).opened ids := by
      dsimp only [realOf]; unfold realBank; by_cases hp : p ∈ C
      · simp [hp]
      · by_cases hids : ids.all (· < cap κ) = true
        · simp only [hp, ↓reduceIte]; rw [ite_eq_left hids]
          cases hs : (s1.simHCom.hcom.bank p).opened ids with
          | some v => exact (hInv1.bankRel p).honestOpenedSub hp ids v hids hs
          | none =>
            have hS := hSync hids; rw [hs] at hS
            cases hI : (ideal.hcomAnd.hcom.bank p).opened ids <;> simp [hI] at hS ⊢
        · simp only [hp, ↓reduceIte]; rw [ite_eq_right hids]
    have hAb : ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank p).aborted =
        (s1.simHCom.hcom.bank p).aborted := by
      dsimp only [realOf]; unfold realBank; split_ifs <;> rfl
    have hEq : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
        (.hcom ⟨p, .queryOpen ids⟩) =
        (resS.1, (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom) := by
      simp [resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
        hOp, hAb]
    rw [hEq]; exact ⟨rfl, rfl⟩

private theorem realOf_hcomSub_backdoor_deliver_body {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ}
    {κ : ℕ} {s1 : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv1 : GoodInv C cap otCap κ s1 ideal track) (p : Fin 2) (cmd : HComBackdoor)
    (hCmd : (∃ id, cmd = .deliverCommit id) ∨ (∃ ids, cmd = .deliverOpen ids))
    (inUser : Bool)
    (hRes : ∀ τ,
      ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor (.hcom ⟨p, cmd⟩)).1 =
        (s1.simHCom.stepBackdoor (.hcom ⟨p, cmd⟩)).1)
    (hSimBits : ∀ q,
      ((s1.simHCom.stepBackdoor (.hcom ⟨p, cmd⟩)).2.hcom.bank q).bits =
        (s1.simHCom.hcom.bank q).bits ∧
      ((s1.simHCom.stepBackdoor (.hcom ⟨p, cmd⟩)).2.hcom.bank q).opened =
        (s1.simHCom.hcom.bank q).opened)
    (hIdBits : ∀ q,
      let id' := if inUser then (ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, cmd⟩))).2 else ideal
      (id'.hcomAnd.hcom.bank q).bits = (ideal.hcomAnd.hcom.bank q).bits ∧
      (id'.hcomAnd.hcom.bank q).opened = (ideal.hcomAnd.hcom.bank q).opened)
    (hBankP : ∀ τ, p ∉ C →
      ((s1.simHCom.stepBackdoor (.hcom ⟨p, cmd⟩)).2.hcom.bank p).cap =
        (s1.simHCom.hcom.bank p).cap ∧
      ((s1.simHCom.stepBackdoor (.hcom ⟨p, cmd⟩)).2.hcom.bank p).aborted =
        (s1.simHCom.hcom.bank p).aborted ∧
      ((s1.simHCom.stepBackdoor (.hcom ⟨p, cmd⟩)).2.hcom.bank p).comDelivered =
        (((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
          (.hcom ⟨p, cmd⟩)).2.hcom.bank p).comDelivered ∧
      ((s1.simHCom.stepBackdoor (.hcom ⟨p, cmd⟩)).2.hcom.bank p).openDelivered =
        (((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
          (.hcom ⟨p, cmd⟩)).2.hcom.bank p).openDelivered)
    (τ : FullTape (otCap κ) κ) :
    let resS := s1.simHCom.stepBackdoor (.hcom ⟨p, cmd⟩)
    let sim' : ComOTSimState := { s1 with simHCom := resS.2 }
    let ideal' := if inUser then (ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, cmd⟩))).2 else ideal
    let real := realOf C (cap κ) (otCap κ) κ s1 ideal track τ
    let res := real.hcom.stepBackdoor (.hcom ⟨p, cmd⟩)
    (.inr resS.1 : RoutedNetR HComAndOutput (Option HComAndOutput)) = .inr res.1 ∧
      realOf C (cap κ) (otCap κ) κ sim' ideal' track τ = { real with hcom := res.2 } := by
  intro resS sim' ideal' real res
  have hIdOT : ideal'.otSlots = ideal.otSlots := by
    cases inUser <;> simp [ideal', ComOTState.stepBackdoor]
  have hParts := realOf_parts_of_hcom_eq (sim₂ := sim') (ideal₂ := ideal') hInv1 rfl rfl rfl rfl
    rfl hIdOT (fun q _ j _ => congrFun (hIdBits q).1 j)
    (fun s _ ot _ _ => congrFun (hSimBits (1 - s)).1 _) τ
  have hBitsEq : ∀ (q : Fin 2) (hqC : q ∉ C),
      (fun j => if j < cap κ then (ideal'.hcomAnd.hcom.bank q).bits j
        else if ((sim'.simHCom.hcom.bank q).bits j).isSome then
          some (effScratchBit C (cap κ) (otCap κ) κ sim' ideal' track τ q j) else none) =
      (fun j => if j < cap κ then (ideal.hcomAnd.hcom.bank q).bits j
        else if ((s1.simHCom.hcom.bank q).bits j).isSome then
          some (effScratchBit C (cap κ) (otCap κ) κ s1 ideal track τ q j) else none) :=
    fun q hqC => funext fun j => by
      rw [(hIdBits q).1, (hSimBits q).1]; by_cases hj : j < cap κ
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        cases hs : (s1.simHCom.hcom.bank q).bits j
        · rfl
        · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
          exact hParts.2.2 q hqC j (by omega) ((hInv1.bankRel q).simBitsLt j (by simp [hs]))
  refine ⟨by rw [hRes τ],
    realOf_hcom_eq_of_parts hParts.1 hParts.2.1 (fun q => ?_) (fun q d' => ?_)⟩
  · by_cases hqp : q = p
    · subst hqp
      dsimp only [real, res, realOf]; unfold realBank
      by_cases hpC : q ∈ C
      · simp [hpC, sim', resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor]
      · have hBP := hBankP τ hpC
        have hRealMeta :
            (((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
                (.hcom ⟨q, cmd⟩)).2.hcom.bank q).cap = (s1.simHCom.hcom.bank q).cap ∧
            (((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
                (.hcom ⟨q, cmd⟩)).2.hcom.bank q).bits =
              (realBank C (cap κ) (otCap κ) κ s1 ideal track τ q).bits ∧
            (((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
                (.hcom ⟨q, cmd⟩)).2.hcom.bank q).opened =
              (realBank C (cap κ) (otCap κ) κ s1 ideal track τ q).opened ∧
            (((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
                (.hcom ⟨q, cmd⟩)).2.hcom.bank q).aborted = (s1.simHCom.hcom.bank q).aborted := by
          rcases hCmd with ⟨id, rfl⟩ | ⟨ids, rfl⟩ <;>
            (simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
              Function.update_self, realOf, realBank, hpC, ↓reduceIte]
             split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩)
        simp only [hpC, ↓reduceIte]
        refine HComState.ext ?_ ?_ ?_ ?_ ?_ ?_
        · exact hBP.1.trans hRealMeta.1.symm
        · refine Eq.trans ?_ hRealMeta.2.1.symm
          simpa only [realBank, hpC, ↓reduceIte] using hBitsEq q hpC
        · exact hBP.2.2.1
        · refine Eq.trans ?_ hRealMeta.2.2.1.symm
          funext ids; simp only [realBank, hpC, ↓reduceIte]; rw [(hIdBits q).2, (hSimBits q).2]
        · exact hBP.2.2.2
        · exact hBP.2.1.trans hRealMeta.2.2.2.symm
    · have hSimQ : sim'.simHCom.hcom.bank q = s1.simHCom.hcom.bank q := by
        simp [sim', resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          Function.update_of_ne hqp]
      have hResQ : res.2.hcom.bank q = real.hcom.hcom.bank q := by
        simp [res, HComAndState.stepBackdoor, HCom2State.stepBackdoor, Function.update_of_ne hqp]
      rw [hResQ]; dsimp only [real, realOf]; unfold realBank; by_cases hqC : q ∈ C
      · simp [hqC, hSimQ]
      · simp only [hqC, ↓reduceIte, hSimQ, HComState.mk.injEq, true_and, and_true]
        refine ⟨?_, funext fun ids => by rw [(hIdBits q).2]⟩
        have hB := hBitsEq q hqC
        dsimp only [sim'] at hB
        rwa [(hSimBits q).1] at hB
  · have hIdA : ideal'.hcomAnd.andSlots = ideal.hcomAnd.andSlots := by
      cases inUser <;> simp [ideal', ComOTState.stepBackdoor, HComAndState.stepBackdoor]
    have hSimA : sim'.simHCom.andSlots = s1.simHCom.andSlots := by
      simp [sim', resS, HComAndState.stepBackdoor]
    simp [real, res, realOf, HComAndState.stepBackdoor, hIdA, hSimA]

private theorem realOf_hcomSub_backdoor_deliverCommit {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ}
    {κ : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (id : ℕ) :
    ∃ r sim' ideal',
      ProbOracleComp.runWith (idealPureOracle C)
          (simHandleHComSub C (cap κ) (.inr (.hcom ⟨p, .deliverCommit id⟩)) sim) ideal =
        PMF.pure ((r, sim'), ideal') ∧
      ∀ τ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        let res := real.hcom.stepBackdoor (.hcom ⟨p, .deliverCommit id⟩)
        r = .inr res.1 ∧
          realOf C (cap κ) (otCap κ) κ sim' ideal' track τ = { real with hcom := res.2 } := by
  obtain ⟨s1, hRun, hInv1, hReal1, hSync⟩ := runWith_simSyncCommit_realOf hInv p id
  let resS := s1.simHCom.stepBackdoor (.hcom ⟨p, .deliverCommit id⟩)
  let sim' : ComOTSimState := { s1 with simHCom := resS.2 }
  let ideal' := if id < cap κ then (ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, .deliverCommit id⟩))).2
    else ideal
  refine ⟨.inr resS.1, sim', ideal', ?_, fun τ => ?_⟩
  · simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hRun, PMF.pure_bind]
    by_cases hid : id < cap κ
    · simp only [hid, ↓reduceIte, ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
      simp [idealPureOracle, routedPure_inr, ProbOracleComp.runWith_pure, sim', ideal', hid, resS]
    · simp [hid, ProbOracleComp.runWith_pure, sim', ideal', resS]
  · dsimp only; rw [← hReal1 τ]
    have hBits : ∀ τ', (((realOf C (cap κ) (otCap κ) κ s1 ideal track τ').hcom.hcom.bank p).bits
        id).isSome = ((s1.simHCom.hcom.bank p).bits id).isSome := fun τ' => by
      dsimp only [realOf]; unfold realBank; by_cases hp : p ∈ C
      · simp [hp]
      · by_cases hid : id < cap κ
        · simp [hp, hid, hSync hid]
        · simp only [hp, hid, ↓reduceIte]; cases (s1.simHCom.hcom.bank p).bits id <;> rfl
    have hAb : ∀ τ', ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ').hcom.hcom.bank p).aborted =
        (s1.simHCom.hcom.bank p).aborted := fun τ' => by
      dsimp only [realOf]; unfold realBank; split_ifs <;> rfl
    simpa only [decide_eq_true_eq] using
      realOf_hcomSub_backdoor_deliver_body hInv1 p (.deliverCommit id) (Or.inl ⟨id, rfl⟩)
        (decide (id < cap κ))
        (fun τ' => by
          simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            hBits τ', hAb τ']; split_ifs <;> rfl)
        (fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor,
              HComState.stepBackdoor, Function.update_self]; split_ifs <;> exact ⟨rfl, rfl⟩
          · simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, Function.update_of_ne hqp])
        (fun q => by
          by_cases hid : id < cap κ
          · by_cases hqp : q = p
            · subst hqp; simp only [hid, decide_true, ↓reduceIte, ComOTState.stepBackdoor,
                HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
                Function.update_self]; split_ifs <;> exact ⟨rfl, rfl⟩
            · simp [hid, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
                HCom2State.stepBackdoor, Function.update_of_ne hqp]
          · simp [hid])
        (fun τ' hpC => by
          simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
            Function.update_self, hBits τ', hAb τ']
          split_ifs <;> simp [realOf, realBank, hpC])
        τ

private theorem realOf_hcomSub_backdoor_deliverOpen {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ}
    {κ : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (ids : List ℕ) :
    ∃ r sim' ideal',
      ProbOracleComp.runWith (idealPureOracle C)
          (simHandleHComSub C (cap κ) (.inr (.hcom ⟨p, .deliverOpen ids⟩)) sim) ideal =
        PMF.pure ((r, sim'), ideal') ∧
      ∀ τ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        let res := real.hcom.stepBackdoor (.hcom ⟨p, .deliverOpen ids⟩)
        r = .inr res.1 ∧
          realOf C (cap κ) (otCap κ) κ sim' ideal' track τ = { real with hcom := res.2 } := by
  obtain ⟨s1, hRun, hInv1, hReal1, hSync⟩ := runWith_simSyncOpen_realOf hInv p ids
  let resS := s1.simHCom.stepBackdoor (.hcom ⟨p, .deliverOpen ids⟩)
  let sim' : ComOTSimState := { s1 with simHCom := resS.2 }
  let ideal' := if ids.all (· < cap κ) then
      (ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, .deliverOpen ids⟩))).2
    else ideal
  refine ⟨.inr resS.1, sim', ideal', ?_, fun τ => ?_⟩
  · simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hRun, PMF.pure_bind]
    by_cases hids : ids.all (· < cap κ) = true
    · simp only [hids, ↓reduceIte, ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
      simp only [idealPureOracle, routedPure_inr, PMF.pure_bind, ProbOracleComp.runWith_pure,
        sim', ideal', hids, ↓reduceIte, resS]
    · simp [hids, ProbOracleComp.runWith_pure, sim', ideal', resS]
  · dsimp only; rw [← hReal1 τ]
    have hOp : ∀ τ', (((realOf C (cap κ) (otCap κ) κ s1 ideal track τ').hcom.hcom.bank p).opened
        ids).isSome = ((s1.simHCom.hcom.bank p).opened ids).isSome := fun τ' => by
      dsimp only [realOf]; unfold realBank; by_cases hp : p ∈ C
      · simp [hp]
      · by_cases hids : ids.all (· < cap κ) = true
        · simp only [hp, hids, ↓reduceIte, hSync hids]
        · simp only [hp, ↓reduceIte]; rw [ite_eq_right hids]
    have hAb : ∀ τ', ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ').hcom.hcom.bank p).aborted =
        (s1.simHCom.hcom.bank p).aborted := fun τ' => by
      dsimp only [realOf]; unfold realBank; split_ifs <;> rfl
    exact realOf_hcomSub_backdoor_deliver_body hInv1 p (.deliverOpen ids) (Or.inr ⟨ids, rfl⟩)
      (ids.all (· < cap κ))
      (fun τ' => by
        simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
          hOp τ', hAb τ']; split_ifs <;> rfl)
      (fun q => by
        by_cases hqp : q = p
        · subst hqp; simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor,
            HComState.stepBackdoor, Function.update_self]; split_ifs <;> exact ⟨rfl, rfl⟩
        · simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, Function.update_of_ne hqp])
      (fun q => by
        by_cases hids : ids.all (· < cap κ) = true
        · by_cases hqp : q = p
          · subst hqp; simp only [hids, ↓reduceIte, ComOTState.stepBackdoor,
              HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
              Function.update_self]; split_ifs <;> exact ⟨rfl, rfl⟩
          · simp [hids, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
              HCom2State.stepBackdoor, Function.update_of_ne hqp]
        · simp [hids])
      (fun τ' hpC => by
        simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
          Function.update_self, hOp τ', hAb τ']
        split_ifs <;> simp [realOf, realBank, hpC])
      τ

private theorem realOf_hcomSub_backdoor_abort {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ}
    {κ : ℕ} {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) :
    ∃ r sim' ideal',
      ProbOracleComp.runWith (idealPureOracle C)
          (simHandleHComSub C (cap κ) (.inr (.hcom ⟨p, .abort⟩)) sim) ideal =
        PMF.pure ((r, sim'), ideal') ∧
      ∀ τ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        let res := real.hcom.stepBackdoor (.hcom ⟨p, .abort⟩)
        r = .inr res.1 ∧
          realOf C (cap κ) (otCap κ) κ sim' ideal' track τ = { real with hcom := res.2 } := by
  let resS := sim.simHCom.stepBackdoor (.hcom ⟨p, .abort⟩)
  let sim' : ComOTSimState := { sim with simHCom := resS.2 }
  let ideal' := (ideal.stepBackdoor (.hcomAnd (.hcom ⟨p, .abort⟩))).2
  refine ⟨.inr resS.1, sim', ideal', ?_, fun τ => ?_⟩
  · simp only [simHandleHComSub, ProbOracleComp.runWith_bind]
    erw [ProbOracleComp.runWith_query]
    simp [idealPureOracle, routedPure_inr, ProbOracleComp.runWith_pure, sim', ideal', resS]
  · dsimp only
    have hSimBits : ∀ q, (sim'.simHCom.hcom.bank q).bits = (sim.simHCom.hcom.bank q).bits ∧
        (sim'.simHCom.hcom.bank q).opened = (sim.simHCom.hcom.bank q).opened := fun q => by
      by_cases hqp : q = p <;> simp [sim', resS, HComAndState.stepBackdoor,
        HCom2State.stepBackdoor, HComState.stepBackdoor, hqp]
    have hIdBits : ∀ q, (ideal'.hcomAnd.hcom.bank q).bits = (ideal.hcomAnd.hcom.bank q).bits ∧
        (ideal'.hcomAnd.hcom.bank q).opened = (ideal.hcomAnd.hcom.bank q).opened := fun q => by
      by_cases hqp : q = p <;> simp [ideal', ComOTState.stepBackdoor, HComAndState.stepBackdoor,
        HCom2State.stepBackdoor, HComState.stepBackdoor, hqp]
    have hParts := realOf_parts_of_hcom_eq (sim₂ := sim') (ideal₂ := ideal') hInv rfl rfl rfl rfl
      rfl rfl (fun q _ j _ => congrFun (hIdBits q).1 j)
      (fun s _ ot _ _ => congrFun (hSimBits (1 - s)).1 _) τ
    refine ⟨rfl, realOf_hcom_eq_of_parts hParts.1 hParts.2.1 (fun q => ?_) (fun q d' => ?_)⟩
    · simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
      by_cases hqp : q = p
      · subst hqp; rw [Function.update_self]; dsimp only [realOf]; unfold realBank
        by_cases hpC : q ∈ C
        · simp [hpC, sim', resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
            HComState.stepBackdoor]
        · have hCap : (sim'.simHCom.hcom.bank q).cap = (sim.simHCom.hcom.bank q).cap := by
            simp [sim', resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
              HComState.stepBackdoor]
          have hAb : (sim'.simHCom.hcom.bank q).aborted = true := by
            simp [sim', resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
              HComState.stepBackdoor]
          have hCD : (sim'.simHCom.hcom.bank q).comDelivered =
              (sim.simHCom.hcom.bank q).comDelivered := by
            simp [sim', resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
              HComState.stepBackdoor]
          have hOD : (sim'.simHCom.hcom.bank q).openDelivered =
              (sim.simHCom.hcom.bank q).openDelivered := by
            simp [sim', resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
              HComState.stepBackdoor]
          simp only [hpC, ↓reduceIte, hCap, hAb, hCD, hOD, (hSimBits q).1, (hSimBits q).2,
            (hIdBits q).1, (hIdBits q).2, HComState.mk.injEq, true_and, and_true]
          funext j; by_cases hj : j < cap κ
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            cases hs : (sim.simHCom.hcom.bank q).bits j
            · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
              exact hParts.2.2 q hpC j (by omega) ((hInv.bankRel q).simBitsLt j (by simp [hs]))
      · rw [Function.update_of_ne hqp]
        have hSimQ : sim'.simHCom.hcom.bank q = sim.simHCom.hcom.bank q := by
          simp [sim', resS, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
            Function.update_of_ne hqp]
        dsimp only [realOf]; unfold realBank; by_cases hqC : q ∈ C
        · simp [hqC, hSimQ]
        · simp only [hqC, ↓reduceIte, hSimQ, (hIdBits q).1, (hIdBits q).2, HComState.mk.injEq,
            true_and, and_true]
          funext j; by_cases hj : j < cap κ
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            cases hs : (sim.simHCom.hcom.bank q).bits j
            · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
              exact hParts.2.2 q hqC j (by omega) ((hInv.bankRel q).simBitsLt j (by simp [hs]))
    · simp [realOf, sim', resS, ideal', ComOTState.stepBackdoor, HComAndState.stepBackdoor]

private theorem realOf_hcomSub_backdoor_hcom {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (p : Fin 2) (hq : HComBackdoor) :
    ∃ r sim' ideal',
      ProbOracleComp.runWith (idealPureOracle C)
          (simHandleHComSub C (cap κ) (.inr (.hcom ⟨p, hq⟩)) sim) ideal =
        PMF.pure ((r, sim'), ideal') ∧
      ∀ τ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        let res := real.hcom.stepBackdoor (.hcom ⟨p, hq⟩)
        r = .inr res.1 ∧
          realOf C (cap κ) (otCap κ) κ sim' ideal' track τ = { real with hcom := res.2 } := by
  cases hq with
  | queryCommit id => exact realOf_hcomSub_backdoor_queryCommit hInv p id
  | queryOpen ids => exact realOf_hcomSub_backdoor_queryOpen hInv p ids
  | deliverCommit id => exact realOf_hcomSub_backdoor_deliverCommit hInv p id
  | deliverOpen ids => exact realOf_hcomSub_backdoor_deliverOpen hInv p ids
  | abort => exact realOf_hcomSub_backdoor_abort hInv p

private theorem realOf_hcomSub_backdoor_and {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) (bq : HComAndBackdoor)
    (hbq : (∃ p d, bq = .queryAnd p d) ∨ (∃ p d, bq = .deliverAnd p d) ∨
      (∃ p d, bq = .abortAnd p d)) :
    ∃ r sim' ideal',
      ProbOracleComp.runWith (idealPureOracle C)
          (simHandleHComSub C (cap κ) (.inr bq) sim) ideal =
        PMF.pure ((r, sim'), ideal') ∧
      ∀ τ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        let res := real.hcom.stepBackdoor bq
        r = .inr res.1 ∧
          realOf C (cap κ) (otCap κ) κ sim' ideal' track τ = { real with hcom := res.2 } := by
  rcases hbq with ⟨p, idD, rfl⟩ | ⟨p, idD, rfl⟩ | ⟨p, idD, rfl⟩
  · obtain ⟨s1, hRun, hInv1, hReal1, hSync⟩ := runWith_simSyncAnd_realOf hInv p idD
    let resS := s1.simHCom.stepBackdoor (.queryAnd p idD)
    have hS2 : resS.2 = s1.simHCom := by
      simp only [resS, HComAndState.stepBackdoor]; cases s1.simHCom.andSlots p idD <;> rfl
    refine ⟨.inr resS.1, s1, ideal, ?_, fun τ => ?_⟩
    · simp [simHandleHComSub, hRun, resS, hS2]
    · dsimp only; rw [← hReal1 τ]
      have hSlot : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.andSlots p idD =
          s1.simHCom.andSlots p idD := by
        dsimp only [realOf]; split_ifs with h
        · exact (hSync h.1 h.2).symm
        · rfl
      have hAb : ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank p).aborted =
          (s1.simHCom.hcom.bank p).aborted := by
        dsimp only [realOf]; unfold realBank; split_ifs <;> rfl
      have hEq : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
          (.queryAnd p idD) = (resS.1, (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom) := by
        simp only [resS, HComAndState.stepBackdoor, hSlot, hAb]
        cases s1.simHCom.andSlots p idD <;> rfl
      rw [hEq]; exact ⟨rfl, rfl⟩
  · obtain ⟨s1, hRun, hInv1, hReal1, hSync⟩ := runWith_simSyncAnd_realOf hInv p idD
    let resS := s1.simHCom.stepBackdoor (.deliverAnd p idD)
    let sim' : ComOTSimState := { s1 with simHCom := resS.2 }
    let ideal' := if idD < cap κ then (ideal.stepBackdoor (.hcomAnd (.deliverAnd p idD))).2
      else ideal
    refine ⟨.inr resS.1, sim', ideal', ?_, fun τ => ?_⟩
    · simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hRun, PMF.pure_bind]
      by_cases hlt : idD < cap κ
      · simp only [hlt, ↓reduceIte, ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
        simp [idealPureOracle, routedPure_inr, ProbOracleComp.runWith_pure, sim', ideal', hlt, resS]
      · simp [hlt, ProbOracleComp.runWith_pure, sim', ideal', resS]
    · dsimp only; rw [← hReal1 τ]
      have hSlot : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.andSlots p idD =
          s1.simHCom.andSlots p idD := by
        dsimp only [realOf]; split_ifs with h
        · exact (hSync h.1 h.2).symm
        · rfl
      have hAb : ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom.bank p).aborted =
          (s1.simHCom.hcom.bank p).aborted := by
        dsimp only [realOf]; unfold realBank; split_ifs <;> rfl
      have hSimH : sim'.simHCom.hcom = s1.simHCom.hcom := by
        simp only [sim', resS, HComAndState.stepBackdoor]
        split_ifs <;> try rfl
        cases s1.simHCom.andSlots p idD <;> rfl
      have hIdH : ideal'.hcomAnd.hcom = ideal.hcomAnd.hcom := by
        by_cases hlt : idD < cap κ
        · simp only [ideal', hlt, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor]
          split_ifs <;> try rfl
          cases ideal.hcomAnd.andSlots p idD <;> rfl
        · simp [ideal', hlt]
      have hIdOT : ideal'.otSlots = ideal.otSlots := by
        by_cases hlt : idD < cap κ <;> simp [ideal', hlt, ComOTState.stepBackdoor]
      have hParts := realOf_parts_of_hcom_eq (sim₂ := sim') (ideal₂ := ideal') hInv1 rfl rfl rfl rfl
        rfl hIdOT (fun q _ j _ => by rw [hIdH]) (fun s _ ot _ _ => by rw [hSimH]) τ
      have hRes1 : ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
          (.deliverAnd p idD)).1 = resS.1 := by
        simp only [resS, HComAndState.stepBackdoor, hSlot, hAb]
        split_ifs <;> try rfl
        cases s1.simHCom.andSlots p idD <;> rfl
      refine ⟨by rw [hRes1],
        realOf_hcom_eq_of_parts hParts.1 hParts.2.1 (fun q => ?_) (fun q d' => ?_)⟩
      · have hRH : ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
            (.deliverAnd p idD)).2.hcom =
            (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom := by
          simp only [HComAndState.stepBackdoor]
          split_ifs <;> try rfl
          cases (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.andSlots p idD <;> rfl
        rw [hRH]; dsimp only [realOf]; unfold realBank; by_cases hqC : q ∈ C
        · simp [hqC, hSimH]
        · simp only [hqC, ↓reduceIte, hSimH, hIdH, HComState.mk.injEq, true_and, and_true]
          funext j; by_cases hj : j < cap κ
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            cases hs : (s1.simHCom.hcom.bank q).bits j
            · rfl
            · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
              exact hParts.2.2 q hqC j (by omega) ((hInv1.bankRel q).simBitsLt j (by simp [hs]))
      · simp only [HComAndState.stepBackdoor, hSlot, hAb]
        dsimp only [realOf]
        by_cases hpd : q = p ∧ d' = idD
        · rcases hpd with ⟨rfl, rfl⟩
          have hAbId := (hInv1.bankRel q).abortedEq
          by_cases hq : q ∉ C ∧ d' < cap κ
          · have hSy := hSync hq.1 hq.2
            rw [ite_eq_left hq]
            simp only [ideal', hq.2, ↓reduceIte, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
              ← hAbId]
            rw [hSy]
            split_ifs
            · cases ideal.hcomAnd.andSlots q d' <;> simp [HComAndState.setAnd, hq.1, hq.2]
            · simp [hq.1, hq.2]
          · rw [ite_eq_right hq]
            simp only [sim', resS, HComAndState.stepBackdoor]
            split_ifs
            · cases s1.simHCom.andSlots q d' <;> simp [HComAndState.setAnd, hq]
            · simp [hq]
        · have hne : q ≠ p ∨ d' ≠ idD := not_and_or.mp hpd
          have hUpd : ∀ (f : Fin 2 → ℕ → AndSlotState) v,
              Function.update f p (Function.update (f p) idD v) q d' = f q d' := fun f v => by
            exact update₂_of_ne f p q idD d' v hne
          have hSimNe : sim'.simHCom.andSlots q d' = s1.simHCom.andSlots q d' := by
            simp only [sim', resS, HComAndState.stepBackdoor]
            split_ifs <;> try rfl
            cases s1.simHCom.andSlots p idD <;> simp [HComAndState.setAnd, hUpd]
          have hIdNe : ideal'.hcomAnd.andSlots q d' = ideal.hcomAnd.andSlots q d' := by
            by_cases hlt : idD < cap κ
            · simp only [ideal', hlt, ↓reduceIte, ComOTState.stepBackdoor,
                HComAndState.stepBackdoor]
              split_ifs <;> try rfl
              cases ideal.hcomAnd.andSlots p idD <;> simp [HComAndState.setAnd, hUpd]
            · simp [ideal', hlt]
          by_cases hq : q ∉ C ∧ d' < cap κ
          · rw [ite_eq_left hq, hIdNe]
            split_ifs
            · cases s1.simHCom.andSlots p idD <;> simp [HComAndState.setAnd, hUpd, hq.1, hq.2]
            · simp [hq.1, hq.2]
          · rw [ite_eq_right hq, hSimNe]
            split_ifs
            · cases s1.simHCom.andSlots p idD <;> simp [HComAndState.setAnd, hUpd, hq]
            · simp [hq]
  · obtain ⟨s1, hRun, hInv1, hReal1, hSync⟩ := runWith_simSyncAnd_realOf hInv p idD
    let wasVer := match s1.simHCom.andSlots p idD with | .verified _ _ => true | _ => false
    let resS := s1.simHCom.stepBackdoor (.abortAnd p idD)
    let sim' : ComOTSimState := { s1 with simHCom := resS.2 }
    let ideal' := if idD < cap κ && !wasVer then
        (ideal.stepBackdoor (.hcomAnd (.abortAnd p idD))).2
      else ideal
    refine ⟨.inr resS.1, sim', ideal', ?_, fun τ => ?_⟩
    · simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hRun, PMF.pure_bind]
      change ProbOracleComp.runWith (idealPureOracle C)
        (if (decide (idD < cap κ) && !wasVer) = true then _ else _) ideal = _
      by_cases hF : (decide (idD < cap κ) && !wasVer) = true
      · rw [ite_eq_left hF]
        erw [ProbOracleComp.runWith_bind]; erw [ProbOracleComp.runWith_query]
        simp only [idealPureOracle, routedPure_inr, PMF.pure_bind, ProbOracleComp.runWith_pure,
          sim', ideal', hF, ↓reduceIte, resS]
      · rw [ite_eq_right hF]
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind,
          sim', ideal', ite_eq_right hF, resS]
    · dsimp only; rw [← hReal1 τ]
      have hSlot : (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.andSlots p idD =
          s1.simHCom.andSlots p idD := by
        dsimp only [realOf]; split_ifs with h
        · exact (hSync h.1 h.2).symm
        · rfl
      have hSimH : sim'.simHCom.hcom = s1.simHCom.hcom := by
        simp only [sim', resS, HComAndState.stepBackdoor]
        cases s1.simHCom.andSlots p idD <;> rfl
      have hIdH : ideal'.hcomAnd.hcom = ideal.hcomAnd.hcom := by
        by_cases hF : (decide (idD < cap κ) && !wasVer) = true
        · simp only [ideal', hF, ↓reduceIte, ComOTState.stepBackdoor]
          split_ifs
          · simp only [HComAndState.stepBackdoor]; cases ideal.hcomAnd.andSlots p idD <;> rfl
          · rfl
        · simp [ideal', hF]
      have hIdOT : ideal'.otSlots = ideal.otSlots := by
        by_cases hF : (decide (idD < cap κ) && !wasVer) = true
        · simp only [ideal', hF, ↓reduceIte, ComOTState.stepBackdoor]; split_ifs <;> rfl
        · simp [ideal', hF]
      have hParts := realOf_parts_of_hcom_eq (sim₂ := sim') (ideal₂ := ideal') hInv1 rfl rfl rfl rfl
        rfl hIdOT (fun q _ j _ => by rw [hIdH]) (fun s _ ot _ _ => by rw [hSimH]) τ
      have hRes1 : ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
          (.abortAnd p idD)).1 = resS.1 := by
        simp only [resS, HComAndState.stepBackdoor, hSlot]
        cases s1.simHCom.andSlots p idD <;> rfl
      refine ⟨by rw [hRes1],
        realOf_hcom_eq_of_parts hParts.1 hParts.2.1 (fun q => ?_) (fun q d' => ?_)⟩
      · have hRH : ((realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.stepBackdoor
            (.abortAnd p idD)).2.hcom =
            (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.hcom := by
          simp only [HComAndState.stepBackdoor]
          cases (realOf C (cap κ) (otCap κ) κ s1 ideal track τ).hcom.andSlots p idD <;> rfl
        rw [hRH]; dsimp only [realOf]; unfold realBank; by_cases hqC : q ∈ C
        · simp [hqC, hSimH]
        · simp only [hqC, ↓reduceIte, hSimH, hIdH, HComState.mk.injEq, true_and, and_true]
          funext j; by_cases hj : j < cap κ
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            cases hs : (s1.simHCom.hcom.bank q).bits j
            · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            · simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
              exact hParts.2.2 q hqC j (by omega) ((hInv1.bankRel q).simBitsLt j (by simp [hs]))
      · simp only [HComAndState.stepBackdoor, hSlot]
        dsimp only [realOf]
        by_cases hpd : q = p ∧ d' = idD
        · rcases hpd with ⟨rfl, rfl⟩
          by_cases hq : q ∉ C ∧ d' < cap κ
          · have hSy := hSync hq.1 hq.2
            have hCap := (hInv1.bankRel q).idealCap
            rw [ite_eq_left hq]
            simp only [ideal', hq.2, decide_true, Bool.true_and, wasVer,
              ComOTState.stepBackdoor, hCap]
            rw [hSy]
            cases hA : ideal.hcomAnd.andSlots q d' <;>
              simp [hA, HComAndState.stepBackdoor, HComAndState.setAnd, hq.1, hq.2]
          · rw [ite_eq_right hq]
            simp only [sim', resS, HComAndState.stepBackdoor]
            cases s1.simHCom.andSlots q d' <;> simp [HComAndState.setAnd, hq]
        · have hne : q ≠ p ∨ d' ≠ idD := not_and_or.mp hpd
          have hUpd : ∀ (f : Fin 2 → ℕ → AndSlotState) v,
              Function.update f p (Function.update (f p) idD v) q d' = f q d' := fun f v => by
            exact update₂_of_ne f p q idD d' v hne
          have hSimNe : sim'.simHCom.andSlots q d' = s1.simHCom.andSlots q d' := by
            simp only [sim', resS, HComAndState.stepBackdoor]
            cases s1.simHCom.andSlots p idD <;> simp [HComAndState.setAnd, hUpd]
          have hIdNe : ideal'.hcomAnd.andSlots q d' = ideal.hcomAnd.andSlots q d' := by
            by_cases hF : (decide (idD < cap κ) && !wasVer) = true
            · simp only [ideal', hF, ↓reduceIte, ComOTState.stepBackdoor]
              split_ifs
              · simp only [HComAndState.stepBackdoor]
                cases ideal.hcomAnd.andSlots p idD <;> simp [HComAndState.setAnd, hUpd]
              · rfl
            · simp [ideal', hF]
          by_cases hq : q ∉ C ∧ d' < cap κ
          · rw [ite_eq_left hq, hIdNe]
            cases s1.simHCom.andSlots p idD <;> simp [HComAndState.setAnd, hUpd, hq.1, hq.2]
          · rw [ite_eq_right hq, hSimNe]
            cases s1.simHCom.andSlots p idD <;> simp [HComAndState.setAnd, hUpd, hq]

/-- Exact `0`-error single-step `midKernel` intertwining on slot-`0` `fHComAnd` queries. -/
theorem midKernel_step_sub_hcom (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 HComAndInput HComAndBackdoor) (s : (midMachine cap otCap κ C).State)
    (hs : midInv cap otCap κ C s) :
    (midKernel cap otCap κ C s).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle (.inr (.inr (.sub 0 sq)))).run s₁)) =
      (Machine.closeEval (((midMachine cap otCap κ C).handle
          (.inr (.inr (.sub 0 sq)))).run s)).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  rcases s with ⟨sim, ideal, track⟩ | real
  swap
  · exact midKernel_bind_midHandle_escaped cap otCap κ C _ real
  have hInv : GoodInv C cap otCap κ sim ideal track := hs
  rw [midKernel_bind_midHandle_inr]
  dsimp only [midKernel, updateTrack]
  rw [PMF.bind_map]
  have hLhsStep : ∀ τ : FullTape (otCap κ) κ,
      Machine.closeEval (((corruptRouter C (comOTProtocol cap otCap κ C)).handle
        (.inr (.inr (.sub 0 sq)))).run (packReal cap otCap κ C
          (realOf C (cap κ) (otCap κ) κ sim ideal track τ))) =
      let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
      let res := routedPure C HComAndState.stepInput HComAndState.stepBackdoor sq real.hcom
      PMF.pure (.inr (.inr ⟨0, res.1⟩), packReal cap otCap κ C { real with hcom := res.2 }) :=
    fun τ => closeEval_real_sub_hcom cap otCap κ C sq _
  have hm : (((comOTSim cap otCap κ C).handle (.inr (.sub 0 sq))).run sim) =
      (fun p => (.inr (.inr ⟨0, p.1⟩), p.2)) <$> simHandleHComSub C (cap κ) sq sim := rfl
  erw [hm, ProbOracleComp.runWith_map, PMF.bind_map]
  have hMain : ∃ r sim' ideal',
      ProbOracleComp.runWith (idealPureOracle C) (simHandleHComSub C (cap κ) sq sim) ideal =
        PMF.pure ((r, sim'), ideal') ∧
      ∀ τ,
        let real := realOf C (cap κ) (otCap κ) κ sim ideal track τ
        let res := routedPure C HComAndState.stepInput HComAndState.stepBackdoor sq real.hcom
        r = res.1 ∧
          realOf C (cap κ) (otCap κ) κ sim' ideal' track τ = { real with hcom := res.2 } := by
    rcases sq with ⟨i, cmd⟩ | bq
    · by_cases hi : i ∈ C
      · obtain ⟨r, sim', ideal', hRun, hEq⟩ := realOf_hcomSub_corruptInput hInv hi cmd
        exact ⟨r, sim', ideal', hRun, fun τ => by
          simpa [routedPure_inl, hi] using hEq τ⟩
      · refine ⟨.inl none, sim, ideal, ?_, fun τ => by simp [routedPure_inl, hi]⟩
        simp [simHandleHComSub, hi, ProbOracleComp.runWith_pure]
    · rcases bq with ⟨p, hq⟩ | ⟨p, idD⟩ | ⟨p, idD⟩ | ⟨p, idD⟩
      · obtain ⟨r, sim', ideal', hRun, hEq⟩ := realOf_hcomSub_backdoor_hcom hInv p hq
        exact ⟨r, sim', ideal', hRun, fun τ => by simpa [routedPure_inr] using hEq τ⟩
      · obtain ⟨r, sim', ideal', hRun, hEq⟩ :=
          realOf_hcomSub_backdoor_and hInv _ (Or.inl ⟨p, idD, rfl⟩)
        exact ⟨r, sim', ideal', hRun, fun τ => by simpa [routedPure_inr] using hEq τ⟩
      · obtain ⟨r, sim', ideal', hRun, hEq⟩ :=
          realOf_hcomSub_backdoor_and hInv _ (Or.inr (Or.inl ⟨p, idD, rfl⟩))
        exact ⟨r, sim', ideal', hRun, fun τ => by simpa [routedPure_inr] using hEq τ⟩
      · obtain ⟨r, sim', ideal', hRun, hEq⟩ :=
          realOf_hcomSub_backdoor_and hInv _ (Or.inr (Or.inr ⟨p, idD, rfl⟩))
        exact ⟨r, sim', ideal', hRun, fun τ => by simpa [routedPure_inr] using hEq τ⟩
  obtain ⟨r, sim', ideal', hRun, hEq⟩ := hMain
  rw [hRun, PMF.pure_bind]
  dsimp only [Function.comp_apply, Prod.map]
  rw [← PMF.bind_pure_comp]
  congr 1; funext τ
  dsimp only [Function.comp_apply, id_eq]
  rw [hLhsStep τ]
  obtain ⟨h1, h2⟩ := hEq τ
  simp [h1, h2]

end Cslib.Crypto.Protocols.UC
