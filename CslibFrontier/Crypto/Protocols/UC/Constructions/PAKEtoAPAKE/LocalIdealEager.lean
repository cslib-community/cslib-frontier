/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealEagerSteps
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Hop 1: Exact Equivalence of Ideal Local Execution and Eager-File Ideal Game

This module assembles `eval_idealLocal_eq_idealEager`: exact `0`-error equality between the lazy
simulator execution `idealLocalStep false` and the eager-file ideal game `idealEagerStep`,
dispatched over the per-operation step simulations in `LocalIdealEagerSteps.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_idealLocal_eq_idealEager`: exact output-distribution
  equality between `ProbOracleComp.runWith (idealLocalStep false ...)` and
  `ProbOracleComp.runWith (idealEagerStep ...)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-- Hop 1: exact `0`-error equivalence between the ideal local execution
`ProbOracleComp.runWith (idealLocalStep false ...)` and the eager-file ideal game
`ProbOracleComp.runWith (idealEagerStep ...)`. -/
theorem eval_idealLocal_eq_idealEager (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.runWith
      (idealLocalStep false saltLen outLen keyLen kcLen κ C)
      (Z κ z) (idealLocalInit κ C)).map Prod.fst =
    (ProbOracleComp.runWith
      (idealEagerStep saltLen outLen keyLen kcLen κ C)
      (Z κ z) eagerIdealInit).map Prod.fst := by
  have hstep : ∀ q st, IdealLocalInv κ C st →
      (∀ a st', (a, st') ∈ (idealLocalStep false saltLen outLen keyLen kcLen κ C q st).support →
        IdealLocalInv κ C st') ∧
      (idealLocalStep false saltLen outLen keyLen kcLen κ C q st).bind
          (fun (a, st') => (eagerRelate saltLen outLen κ st').map (a, ·)) =
        (eagerRelate saltLen outLen κ st).bind
          (idealEagerStep saltLen outLen keyLen kcLen κ C q) := by
    intro q ⟨s, f⟩ hinv
    rcases q with ⟨i, x⟩ | aq
    · by_cases hiC : i ∈ C
      · simp only [idealLocalStep, hiC, ↓reduceIte]
        exact eagerRelate_pure_noop hinv fun _ _ => by simp [idealEagerStep, hiC]
      · cases x with
        | storePwdFile uid pw =>
          exact idealLocalStep_sim_storePwdFile saltLen outLen keyLen kcLen κ C i hiC uid pw s f
            hinv
        | serverSession sid uid =>
          exact idealLocalStep_sim_serverSession saltLen outLen keyLen kcLen κ C i hiC sid uid s f
            hinv
        | clientSession sid uid pw =>
          exact idealLocalStep_sim_clientSession saltLen outLen keyLen kcLen κ C i hiC sid uid pw s
            f hinv
        | compromiseFile uid =>
          simp only [idealLocalStep, hiC, ↓reduceIte, fapakeStaticOnInput]
          exact eagerRelate_pure_noop hinv fun _ _ => by simp [idealEagerStep, hiC]
        | poll sid =>
          have hfcor : f.isCorrupt i = false := by
            have hsc := hinv.2.2.2.2.1
            have hcc := hinv.2.2.2.2.2.1
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
              simp [APAKEState.isCorrupt, hsc, hcc, hiC]
          simp only [idealLocalStep, hiC, ↓reduceIte, fapakeStaticOnInput, fapakeOnInput, hfcor,
            Bool.false_eq_true]
          exact eagerRelate_pure_noop hinv fun _ _ => by
            simp [idealEagerStep, hiC, buildEagerState]
    · rcases aq with ⟨i, x⟩ | lq
      · dsimp only [idealLocalStep, pakeToApakeSim, StateT.run]
        simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
        exact eagerRelate_pure_noop hinv fun _ _ => rfl
      · rcases lq with nq | ⟨j, sq⟩
        · cases nq with
          | readPwdFile uid =>
            exact idealLocalStep_sim_outerRead saltLen outLen keyLen kcLen κ C _
              (Or.inl ⟨uid, rfl⟩) s f hinv
          | readServerSalt sid =>
            exact idealLocalStep_sim_outerRead saltLen outLen keyLen kcLen κ C _
              (Or.inr (Or.inl ⟨sid, rfl⟩)) s f hinv
          | readServerConfirm sid =>
            exact idealLocalStep_sim_outerRead saltLen outLen keyLen kcLen κ C _
              (Or.inr (Or.inr (Or.inl ⟨sid, rfl⟩))) s f hinv
          | readClientConfirm sid =>
            exact idealLocalStep_sim_outerRead saltLen outLen keyLen kcLen κ C _
              (Or.inr (Or.inr (Or.inr ⟨sid, rfl⟩))) s f hinv
          | deliverSalt sid salt =>
            exact idealLocalStep_sim_deliverSalt saltLen outLen keyLen kcLen κ C sid salt s f hinv
          | deliverServerConfirm sid tagS =>
            exact idealLocalStep_sim_deliverServerConfirm saltLen outLen keyLen kcLen κ C sid tagS
              s f hinv
          | deliverClientConfirm sid tagC =>
            exact idealLocalStep_sim_deliverClientConfirm saltLen outLen keyLen kcLen κ C sid tagC
              s f hinv
        · fin_cases j
          · rcases sq with ⟨i, px⟩ | bq
            · dsimp only [idealLocalStep, pakeToApakeSim, StateT.run]
              simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
              exact eagerRelate_pure_noop hinv fun _ _ => rfl
            · cases bq with
              | listSessions =>
                exact idealLocalStep_sim_pakeRead saltLen outLen keyLen kcLen κ C _ (Or.inl rfl) s f
                  hinv
              | readSession sid p =>
                exact idealLocalStep_sim_pakeRead saltLen outLen keyLen kcLen κ C _
                  (Or.inr ⟨sid, p, rfl⟩) s f hinv
              | testPwd sid p rwGuess =>
                by_cases hp0 : p = 0
                · subst hp0
                  exact idealLocalStep_sim_pakeTestPwdServer saltLen outLen keyLen kcLen κ C sid
                    rwGuess s f hinv
                · exact idealLocalStep_sim_pakeTestPwdClient saltLen outLen keyLen kcLen κ C sid p
                    hp0 rwGuess s f hinv
              | newKey sid p chosen? =>
                exact idealLocalStep_sim_pakeNewKey saltLen outLen keyLen kcLen κ C sid p chosen? s
                  f hinv
          · exact idealLocalStep_sim_ro saltLen outLen keyLen kcLen κ C sq s f hinv
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (idealLocalStep false saltLen outLen keyLen kcLen κ C)
    (idealEagerStep saltLen outLen keyLen kcLen κ C)
    (eagerRelate saltLen outLen κ)
    (IdealLocalInv κ C)
    (fun q st hinv => (hstep q st hinv).1)
    (fun q st hinv => (hstep q st hinv).2)
    (Z κ z) (idealLocalInit κ C) (idealLocalInit_inv κ C)
  have hinit : eagerRelate saltLen outLen κ (idealLocalInit κ C) = PMF.pure eagerIdealInit := by
    simp only [eagerRelate, idealLocalInit, List.map_nil, List.filter_nil, sampleMissingFiles,
      PMF.pure_map]
    rfl
  rw [hinit, PMF.pure_bind] at hsim
  exact hsim

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
