/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditTokenConcrete

set_option linter.privateModule false

/-!
# Concrete UC anonymous credit token functionality tests

Standalone checks for
`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditTokenConcrete.lean`, exercising
`factMonitor`, `execMachine_fact_inv` (including a multi-query trace witnessing
`totalSpent = 1 ∧ totalGranted = 2 ∧ totalSpent ≤ totalGranted`), `fact_doubleSpend_succWithin`
and `fact_unauthSpend_succWithin`, positive/negative `ACTProgNoIssueAccept` and `actStateSafe` /
`deliverSpendConsumed` witnesses, and sharp `Game.SuccWithin.not_of_lt` separations against
`factNoConsume` and `factNoIssuerAuth` under both `Game.WithinQueries` and custom `Within`
predicates.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcAnonymousCreditTokenFunctionality

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC

private def maxCap : ℕ → ℕ := fun _ => 10

private def ctxCap : ℕ → ℕ := fun _ => 4

private def multiQueryTrace :
    ProbOracleComp (actExecSpec 2 (RoutedNetQ 3 ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput 2) (ACTBackR 2))) Unit := do
  let _ ← queryParty (n := 3) (Out := ACTOutput 2) 1 (.issueReq [] 2)
  let _ ← queryParty (n := 3) (Out := ACTOutput 2) 0 (.issueDecide 0 true)
  let _ ← queryAdv (n := 3) (In := ACTInput) (Out := ACTOutput 2) (.inr (.deliverIssue 0))
  let _ ← queryParty (n := 3) (Out := ACTOutput 2) 1 (.spendReq 0 [] 1)
  let _ ← queryParty (n := 3) (Out := ACTOutput 2) 0 (.spendRefund 0 (some 0))
  let _ ← queryAdv (n := 3) (In := ACTInput) (Out := ACTOutput 2) (.inr (.deliverSpend 0))
  pure ()

private def badIssuePrep :
    ProbOracleComp (actExecSpec 2 (RoutedNetQ 3 ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput 2) (ACTBackR 2))) (ℕ × List Bool × ℕ) := do
  let _ ← queryParty (n := 3) (Out := ACTOutput 2) 0 (.issueDecide 0 true)
  return (0, [], 1)

private def monitorTestProg :
    ℕ → List Bool → ProbOracleComp (actExecSpec 2 (RoutedNetQ 3 ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput 2) (ACTBackR 2))) Unit :=
  fun _ _ => multiQueryTrace

-- Concrete checks for `actStateSafe`, `deliverSpendConsumed`, `ACTMonitorState`,
-- `factMonitorOnInput`, `factMonitorOnBackdoor`, `factNoConsumeSettleSpend`,
-- `factNoConsumeOnBackdoor`, and `factNoIssuerAuthOnInput`.
example :
    actStateSafe maxCap ({ secParam := 2, corrupt := ({2} : Finset (Fin 3)) } : ACTState 2) =
      true ∧
    actStateSafe maxCap ({ secParam := 2, corrupt := ∅, totalSpent := 1, totalGranted := 0 } :
      ACTState 2) = false ∧
    let sPre : ACTState 2 := {
      secParam := 2, corrupt := {2}, totalGranted := 2,
      spendReqs := [{ phase := .decided (some 0) 0 [] 1, client := 1 }],
      notes := [{ id := 0, owner := some 1, credit := 2, refund := 0, ctx := [] }] }
    let sNoCons := factNoConsumeSettleSpend maxCap sPre 0 1 (some 0) 0 [] 1
    (factNoConsumeOnBackdoor maxCap (.deliverSpend 0) sPre).2 = sNoCons ∧
    deliverSpendConsumed (.deliverSpend 0) sPre (factOnBackdoor maxCap (.deliverSpend 0) sPre).2 =
      true ∧
    deliverSpendConsumed (.deliverSpend 0) sPre sNoCons = false ∧
    (factMonitorOnInput maxCap ctxCap 1 (.issueReq [] 2)
      ({ act := { secParam := 2, corrupt := {2} } } : ACTMonitorState 2)).2.violated = false ∧
    (factMonitorOnBackdoor maxCap (.deliverIssue 0)
      ({ act := { secParam := 2, corrupt := {2} } } : ACTMonitorState 2)).2.violated = false ∧
    (factNoIssuerAuthOnInput maxCap ctxCap 2 (.issueDecide 0 true) ({
      secParam := 2, corrupt := {2},
      issueReqs := [{ phase := .pending [] 1, client := 1 }] } : ACTState 2)).2.issueReqs[0]? =
      some { phase := .decided true [] 1, client := 1 } := by
  refine ⟨by decide, by decide, ?_⟩
  dsimp only
  refine ⟨rfl, by decide, by decide, by decide, by decide, rfl⟩

private theorem runFrom_queryParty_fact {i : Fin 3} (hi : i ∉ ({2} : Finset (Fin 3)))
    (x : ACTInput) (st : (execMachine (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) 2
      {2}).State) :
    (execMachine (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) 2 {2}).runFrom
        (queryParty i x) st =
      pure ((factOnInput maxCap ctxCap i x st.2).1,
        (st.1, (factOnInput maxCap ctxCap i x st.2).2)) := by
  erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ (dummyAdversary 3 _ _) 2 {2} hi]
  dsimp only [fact, IdealFunctionality.toProtocol, StateT.run]
  change ((fun p : Option (ACTOutput 2) × ACTState 2 => (p.1, st.1, p.2)) <$>
    ProbOracleComp.sample (pure (factOnInput maxCap ctxCap i x st.2))) = _
  rw [ProbOracleComp.sample_pure, map_pure]

private theorem runFrom_dummyAdv_fact (bq : ACTBackQ) (sF : ACTState 2) :
    (execMachine (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) 2 {2}).runFrom
        (queryAdv (n := 3) (In := ACTInput) (Out := ACTOutput 2) (.inr bq)) ((), sF) =
      pure (.inr (factOnBackdoor maxCap bq sF).1, ((), (factOnBackdoor maxCap bq sF).2)) := by
  erw [Machine.runFrom_query, execMachine_handle_inr]
  dsimp only [dummyAdversary, Machine.id, liftNet, queryNet]
  erw [StateT.run_lift, Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
  simp only [Machine.liftRightProgram_pure]
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map]
  dsimp only [fact, IdealFunctionality.toProtocol, StateT.run]
  erw [ProbOracleComp.sample_pure, map_pure]
  rfl

private def multiQueryTraceFinal : ACTState 2 :=
  { secParam := 2, corrupt := {2}, totalGranted := 2, totalSpent := 1,
    issueReqs := [{ phase := .finalized (some 0), client := 1 }],
    spendReqs := [{ phase := .finalized (some ⟨1, 0⟩), client := 1 }],
    notes := [{ id := 1, owner := some 1, credit := 1, refund := 0, ctx := [] }] }

private theorem multiQueryTrace_run :
    (execMachine (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) 2 {2}).runFrom
        multiQueryTrace ((), { secParam := 2, corrupt := {2} }) =
      pure ((), ((), multiQueryTraceFinal)) := by
  let s0 : ACTState 2 := { secParam := 2, corrupt := {2} }
  let s1 : ACTState 2 :=
    { secParam := 2, corrupt := {2},
      issueReqs := [{ phase := .pending [] 2, client := 1 }] }
  let s2 : ACTState 2 :=
    { secParam := 2, corrupt := {2},
      issueReqs := [{ phase := .decided true [] 2, client := 1 }] }
  let s3 : ACTState 2 :=
    { secParam := 2, corrupt := {2}, totalGranted := 2,
      issueReqs := [{ phase := .finalized (some 0), client := 1 }],
      notes := [{ id := 0, owner := some 1, credit := 2, refund := 0, ctx := [] }] }
  let s4 : ACTState 2 :=
    { secParam := 2, corrupt := {2}, totalGranted := 2,
      issueReqs := [{ phase := .finalized (some 0), client := 1 }],
      spendReqs := [{ phase := .pending 0 [] 1, client := 1 }],
      notes := [{ id := 0, owner := some 1, credit := 2, refund := 0, ctx := [] }] }
  let s5 : ACTState 2 :=
    { secParam := 2, corrupt := {2}, totalGranted := 2,
      issueReqs := [{ phase := .finalized (some 0), client := 1 }],
      spendReqs := [{ phase := .decided (some 0) 0 [] 1, client := 1 }],
      notes := [{ id := 0, owner := some 1, credit := 2, refund := 0, ctx := [] }] }
  have hc1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have hc0 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h1 : (factOnInput maxCap ctxCap 1 (.issueReq [] 2) s0).2 = s1 := by
    simp [s0, s1, factOnInput, maxCap, ctxCap]
  have h2 : (factOnInput maxCap ctxCap 0 (.issueDecide 0 true) s1).2 = s2 := by
    simp [s1, s2, factOnInput]
  have h3 : (factOnBackdoor maxCap (.deliverIssue 0) s2).2 = s3 := by
    simp [s2, s3, factOnBackdoor, ACTState.settleIssue, actOwnerOf, hc1, maxCap]
  have h4 : (factOnInput maxCap ctxCap 1 (.spendReq 0 [] 1) s3).2 = s4 := by
    simp [s3, s4, factOnInput, ACTState.noteOf, findACTNoteIdx, actOwnerOf, hc1, maxCap, ctxCap,
      ACTNote.canSpend, ACTNote.balance]
  have h5 : (factOnInput maxCap ctxCap 0 (.spendRefund 0 (some 0)) s4).2 = s5 := by
    simp [s4, s5, factOnInput, maxCap]
  have h6 : (factOnBackdoor maxCap (.deliverSpend 0) s5).2 = multiQueryTraceFinal := by
    simp [s5, multiQueryTraceFinal, factOnBackdoor, ACTState.settleSpend, findACTNoteIdx,
      actOwnerOf, hc1, maxCap, ACTNote.canSpend, ACTNote.balance]
  dsimp only [multiQueryTrace]
  erw [Machine.runFrom_bind, runFrom_queryParty_fact hc1 _ ((), s0), pure_bind, h1]
  erw [Machine.runFrom_bind, runFrom_queryParty_fact hc0 _ ((), s1), pure_bind, h2]
  erw [Machine.runFrom_bind, runFrom_dummyAdv_fact (.deliverIssue 0) s2, pure_bind, h3]
  erw [Machine.runFrom_bind, runFrom_queryParty_fact hc1 _ ((), s3), pure_bind, h4]
  erw [Machine.runFrom_bind, runFrom_queryParty_fact hc0 _ ((), s4), pure_bind, h5]
  erw [Machine.runFrom_bind, runFrom_dummyAdv_fact (.deliverSpend 0) s5, pure_bind, h6,
    Machine.runFrom_pure]
  rfl

-- Multi-query trace via `execMachine_fact_inv`: issuing `2` credits and spending `1` reaches a
-- supported state preserving `ACTState.Inv maxCap` with
-- `totalSpent = 1 ∧ totalGranted = 2 ∧ totalSpent ≤ totalGranted`.
example :
    let pi : ACTProtocol 2 := (fact 2 maxCap ctxCap).toProtocol
    let st₀ : (execMachine pi (dummyAdversary 3 _ _) 2 {2}).State :=
      ((), { secParam := 2, corrupt := {2} })
    ∃ stFin, ((), stFin) ∈ (Machine.closeEval
        ((execMachine pi (dummyAdversary 3 _ _) 2 {2}).runFrom multiQueryTrace st₀)).support ∧
      stFin.2.Inv maxCap ∧
      stFin.2.totalSpent = 1 ∧ stFin.2.totalGranted = 2 ∧
      stFin.2.totalSpent ≤ stFin.2.totalGranted := by
  intro pi st₀
  let stFin : (execMachine pi (dummyAdversary 3 _ _) 2 {2}).State := ((), multiQueryTraceFinal)
  have hmem : ((), stFin) ∈ (Machine.closeEval
      ((execMachine pi (dummyAdversary 3 _ _) 2 {2}).runFrom multiQueryTrace st₀)).support := by
    dsimp only [pi, st₀, stFin]
    rw [multiQueryTrace_run]
    erw [Machine.mem_support_closeEval_pure]
    rfl
  have hInv : stFin.2.Inv maxCap := by
    have hmem' := hmem
    dsimp only [pi, st₀] at hmem'
    exact (execMachine_fact_inv maxCap ctxCap (dummyAdversary 3 _ _) 2 {2} multiQueryTrace
      ⟨ACTState.inv_init maxCap 2 {2}, rfl⟩ hmem').1
  exact ⟨stFin, hmem, hInv, rfl, rfl, Nat.le_succ 1⟩

private def monitorEnv : Environment 3 ACTInput (ACTOutput 2)
    (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2)) :=
  fun _ _ => multiQueryTrace >>= fun _ => pure true

-- Concrete multi-query passive-monitor equivalence and unconditional safety (`factMonitor`,
-- `eval_exec_factMonitor_eq_fact`, `factMonitor_indistinguishableWithin`, `factMonitorGame`,
-- `factMonitorGame_eq_pure_false`, `factMonitor_safety_succWithin`).
example :
    (exec (factMonitor 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2}
      monitorEnv 2 []).eval =
      (exec (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2}
        monitorEnv 2 []).eval ∧
    Game.IndistinguishableWithin
      (fun Z' κ => (exec (factMonitor 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) {2}
        Z' κ []).eval)
      (fun Z' κ => (exec (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) {2}
        Z' κ []).eval)
      (fun κ q Z' => Game.WithinQueries κ q (fun k z => Z' k z)) (fun _ _ => 0) ∧
    factMonitorGame maxCap ctxCap (dummyAdversary 3 _ _) {2} [] monitorTestProg 2 = PMF.pure false ∧
    Game.SuccWithin (factMonitorGame maxCap ctxCap (dummyAdversary 3 _ _) {2} [])
      (fun κ q p => Game.WithinQueries κ q p) (fun _ _ => 0) :=
  ⟨eval_exec_factMonitor_eq_fact maxCap ctxCap (dummyAdversary 3 _ _) {2} monitorEnv 2 [],
    factMonitor_indistinguishableWithin maxCap ctxCap (dummyAdversary 3 _ _) {2} [] _,
    factMonitorGame_eq_pure_false maxCap ctxCap (dummyAdversary 3 _ _) {2} [] monitorTestProg 2,
    factMonitor_safety_succWithin maxCap ctxCap (dummyAdversary 3 _ _) {2} [] _⟩

-- Double-spend soundness on `fact` vs `Game.SuccWithin.not_of_lt` refutation on `factNoConsume`
-- under both `Game.WithinQueries` (total budget 11) and custom stage-bounded `Within` (budget 3).
example :
    let WithinQ : ℕ → ℕ → ACTDoubleSpendAdv 2 (RoutedNetQ 3 ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput 2) (ACTBackR 2)) → Prop :=
      fun κ q adv => Game.WithinQueries κ q (fun k z => actDoubleSpendProgram 1 k z adv)
    let WithinStage : ℕ → ℕ → ACTDoubleSpendAdv 2 (RoutedNetQ 3 ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput 2) (ACTBackR 2)) → Prop :=
      fun κ q adv => (adv.prep κ []).IsQueryBounded q ∧
        (adv.settle₁ κ [] 0).IsQueryBounded q ∧ (adv.settle₂ κ [] 0).IsQueryBounded q
    (∀ b ∈ (actDoubleSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
      {2} 1 [] (actDoubleSpendAttack 2 1) 2).support, b = false) ∧
    Game.SuccWithin
      (actDoubleSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 [])
      WithinQ (fun _ _ => 0) ∧
    Game.SuccWithin
      (actDoubleSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 [])
      WithinStage (fun _ _ => 0) ∧
    Game.succProbability (actDoubleSpendGame
      (factNoConsume 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
      (actDoubleSpendAttack 2 1) 2) = 1 ∧
    ¬ Game.SuccWithin
      (actDoubleSpendGame (factNoConsume 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
        {2} 1 []) WithinQ (fun _ _ => 1 / 2) ∧
    ¬ Game.SuccWithin
      (actDoubleSpendGame (factNoConsume 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
        {2} 1 []) WithinStage (fun _ _ => 1 / 2) := by
  intro WithinQ WithinStage
  obtain ⟨hqbPrep, hqbS₁, hqbS₂, hqbProg⟩ := actDoubleSpendAttack_isQueryBounded 2 1 2 [] 0 0
  have hsucc : Game.succProbability (actDoubleSpendGame
      (factNoConsume 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
      (actDoubleSpendAttack 2 1) 2) = 1 :=
    succProbability_actDoubleSpendAttack_factNoConsume_eq_one 2 maxCap ctxCap {2} 1 [] 2
      (by simp) (by decide) (by decide) (by decide)
  have hlt : ((fun _ _ => (1 / 2 : NNReal)) 2 11) <
      Game.succProbability (actDoubleSpendGame
        (factNoConsume 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
        (actDoubleSpendAttack 2 1) 2) := by
    rw [hsucc]
    norm_num
  refine ⟨fun b hb => fact_doubleSpend_support_false maxCap ctxCap
        (dummyAdversary (2 + 1) _ _) {2} 1 [] (actDoubleSpendAttack 2 1) 2 hb,
    fact_doubleSpend_succWithin maxCap ctxCap (dummyAdversary (2 + 1) _ _) {2} 1 [] WithinQ,
    fact_doubleSpend_succWithin maxCap ctxCap (dummyAdversary (2 + 1) _ _) {2} 1 [] WithinStage,
    hsucc,
    Game.SuccWithin.not_of_lt 2 11 (actDoubleSpendAttack 2 1) hqbProg hlt,
    Game.SuccWithin.not_of_lt 2 3 (actDoubleSpendAttack 2 1)
      ⟨hqbPrep, hqbS₁.mono (by omega), hqbS₂.mono (by omega)⟩ hlt⟩

-- `ACTProgNoIssueAccept` separation, `fact_unauthSpend_succWithin` soundness, and sharp
-- `Game.SuccWithin.not_of_lt` refutation on `factNoIssuerAuth` under `Game.WithinQueries` and
-- custom `Within`.
example :
    ¬ ACTProgNoIssueAccept badIssuePrep ∧
    ACTProgNoIssueAccept ((actUnauthSpendAttack 2 1 2).prep 2 []) ∧
    let WithinQ : ℕ → ℕ → ACTUnauthSpendAdv 2 (RoutedNetQ 3 ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput 2) (ACTBackR 2)) → Prop :=
      fun κ q adv => ACTProgNoIssueAccept (adv.prep κ []) ∧
        Game.WithinQueries κ q (fun k z => actUnauthSpendProgram 1 k z adv)
    let WithinStage : ℕ → ℕ → ACTUnauthSpendAdv 2 (RoutedNetQ 3 ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput 2) (ACTBackR 2)) → Prop :=
      fun κ q adv => ACTProgNoIssueAccept (adv.prep κ []) ∧
        (adv.prep κ []).IsQueryBounded q ∧ (∀ sid, (adv.settle κ [] sid).IsQueryBounded q)
    (∀ b ∈ (actUnauthSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
      {2} 1 [] (actUnauthSpendAttack 2 1 2) 2).support, b = false) ∧
    Game.SuccWithin
      (actUnauthSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 [])
      WithinQ (fun _ _ => 0) ∧
    Game.SuccWithin
      (actUnauthSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 [])
      WithinStage (fun _ _ => 0) ∧
    Game.succProbability (actUnauthSpendGame
      (factNoIssuerAuth 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
      (actUnauthSpendAttack 2 1 2) 2) = 1 ∧
    ¬ Game.SuccWithin
      (actUnauthSpendGame (factNoIssuerAuth 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
        {2} 1 []) WithinQ (fun _ _ => 1 / 2) ∧
    ¬ Game.SuccWithin
      (actUnauthSpendGame (factNoIssuerAuth 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
        {2} 1 []) WithinStage (fun _ _ => 1 / 2) := by
  have hbad : ¬ ACTProgNoIssueAccept badIssuePrep := by
    intro h
    have hq := (OracleComp.QueriesSatisfy.liftBind_iff.mp h).1
    exact hq rfl
  have hno := (actUnauthSpendAttack_noIssueAccept 2 1 2 2 [] 0).1
  refine ⟨hbad, hno, ?_⟩
  intro WithinQ WithinStage
  have hqb := fun sid => actUnauthSpendAttack_isQueryBounded 2 1 2 2 [] sid
  have hsucc : Game.succProbability (actUnauthSpendGame
      (factNoIssuerAuth 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
      (actUnauthSpendAttack 2 1 2) 2) = 1 :=
    succProbability_actUnauthSpendAttack_factNoIssuerAuth_eq_one 2 maxCap ctxCap {2} 1 2 [] 2
      (by simp) (by decide) (by decide) (by decide) (by decide)
  have hlt : ((fun _ _ => (1 / 2 : NNReal)) 2 7) <
      Game.succProbability (actUnauthSpendGame
        (factNoIssuerAuth 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
        (actUnauthSpendAttack 2 1 2) 2) := by
    rw [hsucc]
    norm_num
  refine ⟨fun b hb => fact_unauthSpend_support_false maxCap ctxCap
        (dummyAdversary (2 + 1) _ _) {2} 1 [] (actUnauthSpendAttack 2 1 2) 2 (by decide) hno hb,
    fact_unauthSpend_succWithin maxCap ctxCap (dummyAdversary (2 + 1) _ _) {2} 1 [] WithinQ
      (by decide) (fun _ _ _ hw => hw.1),
    fact_unauthSpend_succWithin maxCap ctxCap (dummyAdversary (2 + 1) _ _) {2} 1 [] WithinStage
      (by decide) (fun _ _ _ hw => hw.1),
    hsucc,
    Game.SuccWithin.not_of_lt 2 7 (actUnauthSpendAttack 2 1 2) ⟨hno, (hqb 0).2.2⟩ hlt,
    Game.SuccWithin.not_of_lt 2 3 (actUnauthSpendAttack 2 1 2)
      ⟨hno, (hqb 0).1, fun sid => (hqb sid).2.1.mono (by omega)⟩ hlt⟩

end CslibFrontierTests.Crypto.ConcreteUcAnonymousCreditTokenFunctionality
