/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Realize

/-!
# Behavioral UC Realization and Tightness-Separation Tests for Dolev–Strong

Tests `dsSim` and the exact 0-error UC realization of `fbc` (`Realize.lean`) with three genuine
behavioral checks:

1. **Client elaboration for `t = n - 1`**: verifies `realizes_dolevStrong` elaborates for literal
   `n = 3, t = 2` (`3 - 1 = 2`).
2. **Corrupt-sender equivocation in both real and ideal UC executions**: explicit 3-party
   environment `equivocationEnv` (`C = {0}`) injects conflicting round-0 values `10` and `20`,
   runs all rounds, polls both honest parties, and verifies both return `some (.delivered none)`
   with probability `1` in BOTH `(dsProtocol, dummyAdversary)` and `(fbc.toProtocol, dsSim)`.
3. **Threshold tightness separation (`C.card > t` gives UC advantage `1`)**: for `n = 4, t = 1`,
   `C = {0, 1}`, explicit environment `disagreeEnv` outputs `true` with probability `1` against
   `(dsProtocol 4 0 1 ℕ, dummyAdversary)` (party `2` outputs `some 77`, party `3` outputs `none`),
   yet outputs `false` with probability `1` against `(fbc 4 0 ℕ, S)` for **every** simulator `S`
   (by `fbc_agreement`), proving distinguishing advantage `= 1`.
-/

namespace CslibFrontierTests.Crypto.UCDolevStrongRealize

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.DolevStrong
open scoped NNReal

/-! ### 1. Client elaboration check (`3 - 1 = 2`) -/

/-- Unrestricted 3-party dishonest-majority UC realization (`t = 3 - 1 = 2`). -/
theorem realizes_3party_broadcast :
    Realizes (dsProtocol 3 (0 : Fin 3) 2 ℕ) (fbc 3 (0 : Fin 3) ℕ) :=
  realizes_dolevStrong (n := 3) (M := ℕ) (0 : Fin 3)

/-! ### 2. Behavioral helper evaluating a list of network actions + two party polls -/

private def runAdvActions {n : ℕ} :
    List (Fin n ⊕ SyncSigBackQ n ℕ) → ProbOracleComp (DSExecSpec n ℕ) Unit
  | [] => pure ()
  | .inl i :: rest => do
    let _ ← queryAdv (.inr (.inl (.stepParty i)))
    runAdvActions rest
  | .inr q :: rest => do
    let _ ← queryAdv (.inr (.inr (.inr q)))
    runAdvActions rest

private def pureStep {n : ℕ} (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (st : DSHybridState n ℕ × SyncSigState n ℕ) (act : Fin n ⊕ SyncSigBackQ n ℕ) :
    DSHybridState n ℕ × SyncSigState n ℕ :=
  match act with
  | .inl i => if i ∈ C then st else stepHonestParty sender t i st.1 st.2
  | .inr q => (st.1, (st.2.onBackdoor sender (t + 1) q).2)

private theorem closeEval_runAdvActions {n : ℕ} (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) (st : DSHybridState n ℕ × SyncSigState n ℕ) :
    Machine.closeEval ((corruptRouter C (dsProtocol n sender t ℕ κ C)).runFrom
      (runAdvActions acts) st) = PMF.pure ((), acts.foldl (pureStep sender t C) st) := by
  induction acts generalizing st with
  | nil => rw [runAdvActions]; erw [Machine.runFrom_pure, Machine.closeEval_pure]; rfl
  | cons a rest ih =>
    cases a with
    | inl i =>
      dsimp only [runAdvActions, List.foldl, pureStep]
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        closeEval_real_stepParty sender t κ C i, PMF.pure_bind]
      exact ih _
    | inr q =>
      dsimp only [runAdvActions, List.foldl, pureStep]
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        closeEval_real_syncSig sender t κ C (.inr q), PMF.pure_bind]
      exact ih _

private def pollTwoEnv {n : ℕ} (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) (i j : Fin n)
    (v₁ v₂ : Option ℕ) :
    Environment n (BroadcastInput ℕ) (BroadcastOutput ℕ)
      (RoutedNetQ n (BroadcastInput ℕ) (DSFullNetQ n ℕ))
      (RoutedNetR (BroadcastOutput ℕ) (DSFullNetR n ℕ)) := fun _ _ => do
  runAdvActions acts
  let o₁ ← queryParty i .poll
  let o₂ ← queryParty j .poll
  return decide (o₁ = some (.delivered v₁) ∧ o₂ = some (.delivered v₂))

private theorem eval_exec_pollTwoEnv {n : ℕ} (sender i j : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) (v₁ v₂ : Option ℕ) (z : List Bool)
    (hi : i ∉ C) (hj : j ∉ C)
    (hd₁ : (acts.foldl (pureStep sender t C) ({}, { corrupt := C })).1.decided t i = some v₁)
    (hd₂ : (acts.foldl (pureStep sender t C) ({}, { corrupt := C })).1.decided t j = some v₂) :
    (exec (dsProtocol n sender t ℕ) (dummyAdversary n _ _) C
      (pollTwoEnv acts i j v₁ v₂) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  set M₀ := corruptRouter C (dsProtocol n sender t ℕ κ C)
  change Machine.closeEval (M₀.link (pollTwoEnv acts i j v₁ v₂ κ z)) = PMF.pure true
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map]
  have hinit : M₀.init.eval = PMF.pure ({}, { corrupt := C }) := by
    simp only [M₀, corruptRouter, dsProtocol, compose, Machine.comp, hybridWrap, dsHybrid,
      fsyncSig, IdealFunctionality.toProtocol, pure_bind, ProbComp.eval_pure]
  erw [hinit, PMF.pure_bind]
  dsimp only [pollTwoEnv]
  erw [Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_runAdvActions sender t κ C acts, PMF.pure_bind]
  set stF := acts.foldl (pureStep sender t C) ({}, { corrupt := C })
  have hp1 : Machine.closeEval ((M₀.handle (.inl (i, .poll))).run stF) =
      PMF.pure (some (.delivered v₁), stF) := by
    erw [closeEval_real_party sender t κ C i .poll]; simp only [hi, ↓reduceIte]; erw [hd₁]; rfl
  have hp2 : Machine.closeEval ((M₀.handle (.inl (j, .poll))).run stF) =
      PMF.pure (some (.delivered v₂), stF) := by
    erw [closeEval_real_party sender t κ C j .poll]; simp only [hj, ↓reduceIte]; erw [hd₂]; rfl
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp1, PMF.pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp2, PMF.pure_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp

/-! ### 3. Corrupt-sender equivocation in real and ideal UC executions -/

private def equivocationActs : List (Fin 3 ⊕ SyncSigBackQ 3 ℕ) :=
  [ .inl 1, .inl 2,
    .inr (.inject 1 { msg := 10, signers := [0] }),
    .inr (.inject 2 { msg := 20, signers := [0] }),
    .inr .advanceRound,
    .inl 1, .inl 2, .inr .advanceRound,
    .inl 1, .inl 2, .inr .advanceRound,
    .inl 1, .inl 2 ]

/-- In the 3-party corrupt-sender equivocation execution (`C = {0}`), both the real protocol and
the ideal execution with `dsSim` deliver `some (.delivered none)` to parties `1` and `2` with
probability `1`. -/
theorem equivocationEnv_real_and_ideal_true (κ : ℕ) (z : List Bool) :
    let Z := pollTwoEnv equivocationActs 1 2 none none
    (exec (dsProtocol 3 (0 : Fin 3) 2 ℕ) (dummyAdversary 3 _ _) ({0} : Finset (Fin 3)) Z κ z).eval =
        PMF.pure true ∧
      (exec (fbc 3 (0 : Fin 3) ℕ).toProtocol (dsSim 3 (0 : Fin 3) 2 ℕ) ({0} : Finset (Fin 3))
        Z κ z).eval = PMF.pure true := by
  have hreal := eval_exec_pollTwoEnv (0 : Fin 3) 1 2 2 κ {0} equivocationActs none none z
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hreal, (eval_exec_dolevStrong_eq_ideal (0 : Fin 3) 2 {0} (Or.inl (by decide))
    (pollTwoEnv equivocationActs 1 2 none none) κ z).symm.trans hreal⟩

/-! ### 4. Tightness separation: `C.card > t` (`n = 4, t = 1, C = {0, 1}`) has UC advantage `1` -/

private def disagreeActs : List (Fin 4 ⊕ SyncSigBackQ 4 ℕ) :=
  [ .inl 2, .inl 3, .inr .advanceRound,
    .inl 2, .inl 3, .inr (.inject 2 { msg := 77, signers := [0, 1] }),
    .inr .advanceRound, .inl 2, .inl 3 ]

/-- When `C.card = 2 > t = 1` (`n = 4, C = {0, 1}`), `pollTwoEnv disagreeActs 2 3 (some 77) none`
outputs `true` with probability `1` in `dsProtocol 4 0 1 ℕ` and `false` with probability `1`
against `fbc 4 0 ℕ` for **every** simulator `S`, witnessing distinguishing advantage `1`. -/
theorem exceedThreshold_uc_separation
    (S : ExecAdversary 4 (BroadcastInput ℕ) (BroadcastOutput ℕ)
      (BroadcastBackQ 4 ℕ) (BroadcastBackR 4 ℕ)
      (RoutedNetQ 4 (BroadcastInput ℕ) (DSFullNetQ 4 ℕ))
      (RoutedNetR (BroadcastOutput ℕ) (DSFullNetR 4 ℕ)))
    (κ : ℕ) (z : List Bool) :
    advantage (dsProtocol 4 (0 : Fin 4) 1 ℕ) (fbc 4 (0 : Fin 4) ℕ).toProtocol
      (dummyAdversary 4 _ _) S ({0, 1} : Finset (Fin 4))
      (pollTwoEnv disagreeActs 2 3 (some 77) none) κ z = 1 := by
  set C : Finset (Fin 4) := {0, 1}
  have h2 : (2 : Fin 4) ∉ C := by decide
  have h3 : (3 : Fin 4) ∉ C := by decide
  have hreal := eval_exec_pollTwoEnv (0 : Fin 4) 2 3 1 κ C disagreeActs (some 77) none z
    h2 h3 (by decide) (by decide)
  have hideal : (exec (fbc 4 (0 : Fin 4) ℕ).toProtocol S C
      (pollTwoEnv disagreeActs 2 3 (some 77) none) κ z).eval = PMF.pure false := by
    set M₁ := execMachine (fbc 4 (0 : Fin 4) ℕ).toProtocol S κ C
    change Machine.closeEval (M₁.link (pollTwoEnv disagreeActs 2 3 (some 77) none κ z)) =
      PMF.pure false
    simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_map]
    refine (PMF.bind_const M₁.init.eval (PMF.pure false)).symm.trans ?_ |>.symm
    refine congrArg (PMF.bind M₁.init.eval) (funext fun s => ?_)
    dsimp only [pollTwoEnv]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
    set μ := Machine.closeEval (M₁.runFrom (runAdvActions disagreeActs) s)
    refine (PMF.bind_const μ (PMF.pure false)).symm.trans ?_
    refine congrArg (PMF.bind μ) (funext fun ⟨_, sA, sF⟩ => ?_)
    have hp2 : Machine.closeEval ((M₁.handle (.inl (2, .poll))).run (sA, sF)) =
        PMF.pure ((sF.onInput 0 2 .poll).1, (sA, sF)) := by
      erw [execMachine_handle_inl_of_notMem _ _ _ _ h2]
      simp only [fbc, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
        map_pure, BroadcastState.onInput]; split_ifs <;> rfl
    have hp3 : Machine.closeEval ((M₁.handle (.inl (3, .poll))).run (sA, sF)) =
        PMF.pure ((sF.onInput 0 3 .poll).1, (sA, sF)) := by
      erw [execMachine_handle_inl_of_notMem _ _ _ _ h3]
      simp only [fbc, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
        map_pure, BroadcastState.onInput]; split_ifs <;> rfl
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp2, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp3, PMF.pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    have hneq : ¬ ((sF.onInput 0 2 .poll).1 = some (.delivered (some 77)) ∧
        (sF.onInput 0 3 .poll).1 = some (.delivered none)) := by
      rintro ⟨ho2, ho3⟩
      have heq := fbc_agreement (0 : Fin 4) κ C (pure ()) (s₁ := sF) (x := ((), sF))
        (by
          erw [Machine.runFrom_pure, Machine.closeEval_pure]
          exact (PMF.mem_support_pure_iff _ _).mpr rfl)
        ho2 ho3
      cases heq
    simp [hneq]
  rw [advantage, hreal, hideal]
  simp [Game.advantage, Game.succProbability]

end CslibFrontierTests.Crypto.UCDolevStrongRealize
