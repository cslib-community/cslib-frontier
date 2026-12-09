/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.PullAdvanceConcrete
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary

/-!
# Concrete Tests for `PullAdvanceConcrete`

Non-vacuous concrete tests exercising `Cslib.Crypto.Protocols.UC.PullAdvanceConcrete`:
* **Adaptive coin-branching pull witness (`coinBranchPullEnv`)**: verifies `advance_sample_bind`,
  `mem_support_advance_wait_isQueryBounded`, `mem_support_advance_wait_isQueryBounded_total`, exact
  `1 / 2` vs `0` probabilities across `fuel = 0` and `fuel = 1` (`eval_advanceRunFrom_some_mono`,
  `eval_advanceRunFrom_some_le_add_none`, `eval_advanceRunFrom_eq_closeProgram_of_isQueryBounded`,
  `eval_advanceExec_eq_exec_of_isQueryBounded`, `eval_advanceExec_none_eq_zero_of_isQueryBounded`),
  and exact tightness `1 / 2 ≤ 1 / 2` of `advantage_ucPullAdvanceGame_le_timeout`.
* **Non-reflexive distinct-protocol transfer (`pullFlipProto` vs `pullQueryChainProto`)**: lifts a
  1-bit state-flipping protocol `pullFlipProto` (with state `Bool ≠ Unit`) across
  `ucPullAdvanceGame_indistinguishableWithin_ucGame`,
  `ucPullAdvanceGame_indistinguishableWithin_of_ucGame` (over `{Resource := ULift ℕ}`),
  `ucPullAdvanceGame_indistinguishableWithin_twoFuel` (at bound `1 / 2` on `coinBranchPullEnv`),
  and `ucPullAdvanceGame_indistinguishableWithin_of_ucWithinCalls`.
* **Exact `q`-vs-`(q - 1)` fuel and `k`-coin-collapse separations**: verifies
  `eval_ucPullAdvanceGame_pullQueryChain_lt`, `advantage_ucPullAdvance_pullQueryChain_eq_one`,
  `eval_ucPullAdvanceGame_pullCoinChain_eq_pure_true`, and
  `advantage_ucPullAdvance_pullCoinPlusQuery_eq_one` with `Game.IndistinguishableWithin.not_of_lt`
  refutations at `q = 2, fuel = 1` and `k = 3, fuel = 0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcPullAdvance

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Cslib
open scoped NNReal ENNReal

private abbrev pullDummyAdv :
    ExecAdversary 1 Bool Bool Unit Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool) :=
  dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)

/-! ### Witness 1: Adaptive Coin-Branching Pull Program and Exact `1 / 2` Truncation -/

private def coinBranchPullEnv :
    Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool) :=
  fun _ _ => do
    let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
    if c = 0 then
      pure false
    else
      let _ ← queryParty (0 : Fin 1) true
      pure true

private theorem isQueryBounded_coinBranchPullEnv (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (coinBranchPullEnv κ z) 2 ∧
      (coinBranchPullEnv κ z).IsQueryBounded 1 := by
  refine ⟨?_, ?_⟩
  · dsimp only [coinBranchPullEnv, ProbOracleComp.sample, queryParty, ProbOracleComp.query]
    refine ((OracleComp.IsCostBounded.query
      (spec := probOracleSpec
        (execSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)))
      (cost := fun _ => 1) (Sum.inl 1)).bind (m := 1) fun c => ?_).mono (by omega)
    split_ifs
    · exact (OracleComp.IsCostBounded.pure false 0).mono (by omega)
    · exact (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (Sum.inr (Sum.inl ((0 : Fin 1), true)))).bind (m := 0)
        (fun _ => OracleComp.IsCostBounded.pure true 0)
  · dsimp only [coinBranchPullEnv, queryParty]
    refine (ProbOracleComp.isCostBounded_sample (fun _ => 1) (ProbComp.unifFin 1)).bind (m := 1)
      fun c => ?_
    split_ifs
    · exact (OracleComp.IsCostBounded.pure false 0).mono (by omega)
    · exact (ProbOracleComp.isCostBounded_query (fun _ => 1) (Sum.inl ((0 : Fin 1), true))).bind
        (m := 0) (fun _ => OracleComp.IsCostBounded.pure true 0)

private theorem coinBranch_advance_wait_budget (κ : ℕ) (z : List Bool) :
    CompStep.wait (.inl ((0 : Fin 1), true)) (fun _ => pure true) ∈
        (advance (coinBranchPullEnv κ z)).eval.support ∧
      (ProbOracleComp.IsQueryBounded (pure true : ProbOracleComp
        (execSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)) Bool) 0) ∧
      OracleComp.IsQueryBounded (pure true : ProbOracleComp
        (execSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)) Bool) 1 := by
  have hadv : advance (coinBranchPullEnv κ z) =
      ProbComp.unifFin 1 >>= fun c =>
        advance (if c = 0 then pure false
          else queryParty (0 : Fin 1) true >>= fun _ => pure true) := by
    dsimp only [coinBranchPullEnv]
    exact advance_sample_bind (ProbComp.unifFin 1) _
  have hmem : CompStep.wait (.inl ((0 : Fin 1), true)) (fun _ => pure true) ∈
      (advance (coinBranchPullEnv κ z)).eval.support := by
    rw [hadv, ProbComp.eval_bind, PMF.support_bind, Set.mem_iUnion₂]
    refine ⟨(1 : Fin 2), ?_, ?_⟩
    · rw [PMF.mem_support_iff, ProbComp.eval_unifFin,
        Cslib.Probability.PMF.uniformOfFintype_apply]
      simp
    · have hbranch : (if (1 : Fin 2) = 0 then pure false else
          queryParty (0 : Fin 1) true >>= fun _ => pure true) =
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl ((0 : Fin 1), true))))
            (fun _ => pure true) : ProbOracleComp
            (execSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)) Bool) := rfl
      rw [hbranch, advance_query, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff]
  refine ⟨hmem, ?_, ?_⟩
  · exact (mem_support_advance_wait_isQueryBounded
      (isQueryBounded_coinBranchPullEnv κ z).2 hmem).2 true
  · exact (mem_support_advance_wait_isQueryBounded_total
      (isQueryBounded_coinBranchPullEnv κ z).1 hmem).2 true

private theorem eval_coinBranch_advanceRunFrom_zero {P : Protocol 1 Bool Bool Unit Bool}
    (κ : ℕ) (z : List Bool) (st : (execMachine P pullDummyAdv κ ∅).State) :
    ProbComp.eval (Prod.fst <$> advanceRunFrom
        (execMachine P pullDummyAdv κ ∅) 0 (coinBranchPullEnv κ z) st) =
      (ProbComp.unifFin 1).eval.bind fun c =>
        if c = 0 then PMF.pure (some false) else PMF.pure none := by
  have hadv : advance (coinBranchPullEnv κ z) =
      ProbComp.unifFin 1 >>= fun c =>
        advance (if c = 0 then pure false
          else queryParty (0 : Fin 1) true >>= fun _ => pure true) :=
    advance_sample_bind (ProbComp.unifFin 1) _
  dsimp only [advanceRunFrom]
  rw [hadv, bind_assoc, map_bind, ProbComp.eval_bind]
  refine congrArg (PMF.bind (ProbComp.unifFin 1).eval) (funext fun c => ?_)
  fin_cases c
  · simp [advance_pure, ProbComp.eval_pure]
  · simp only [Fin.ext_iff, Fin.val_zero, Nat.one_ne_zero, ↓reduceIte]
    rw [show queryParty (0 : Fin 1) true >>= (fun _ => pure true) =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl ((0 : Fin 1), true))))
        (fun _ => pure true) from rfl]
    erw [advance_query]
    simp [pure_bind, map_pure, ProbComp.eval_pure]

private theorem eval_coinBranch_advanceRunFrom_one (κ : ℕ) (z : List Bool)
    (st : (execMachine pullQueryChainProto pullDummyAdv κ ∅).State) :
    ProbComp.eval (Prod.fst <$> advanceRunFrom
        (execMachine pullQueryChainProto pullDummyAdv κ ∅) 1 (coinBranchPullEnv κ z) st) =
      (ProbComp.unifFin 1).eval.bind fun c =>
        if c = 0 then PMF.pure (some false) else PMF.pure (some true) := by
  have hEq := eval_advanceRunFrom_eq_closeProgram_of_isQueryBounded
    (execMachine pullQueryChainProto pullDummyAdv κ ∅) 1 1 (coinBranchPullEnv κ z)
    (isQueryBounded_coinBranchPullEnv κ z).2 (le_refl 1) st
  rw [hEq]
  dsimp only [coinBranchPullEnv]
  erw [machine_runFrom_sample]
  rw [Machine.closeProgram_bind, Machine.closeProgram_sample, map_bind, ProbComp.eval_bind]
  refine congrArg (PMF.bind (ProbComp.unifFin 1).eval) (funext fun c => ?_)
  fin_cases c
  · simp [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure]
  · simp only [Fin.ext_iff, Fin.val_zero, Nat.one_ne_zero]
    rcases st with ⟨sA, sP⟩
    rw [show queryParty (0 : Fin 1) true >>= (fun _ => pure true) =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl ((0 : Fin 1), true))))
        (fun _ => pure true) from rfl]
    erw [execMachine_runFrom_party pullQueryChainProto pullDummyAdv κ ∅ (0 : Fin 1) true
      (fun _ => pure true) sA sP]
    dsimp only [corruptRouter, pullQueryChainProto, StateT.run]
    simp only [Finset.notMem_empty, ↓reduceIte]
    rcases sP with ⟨⟩
    erw [pure_bind, Machine.runFrom_pure, Machine.closeProgram_pure]
    simp [ProbComp.eval_pure]

private theorem eval_unifFin1_bind_branch {α : Type} [DecidableEq α] (x y z : α) (hx : x ≠ y) :
    ((ProbComp.unifFin 1).eval.bind fun c =>
        if c = 0 then PMF.pure x else PMF.pure y) z =
      (if z = x then (1 / 2 : ℝ≥0∞) else 0) + (if z = y then (1 / 2 : ℝ≥0∞) else 0) := by
  rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, PMF.pure_apply,
    ProbComp.eval_unifFin, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  by_cases hzx : z = x <;> by_cases hzy : z = y
  · exact absurd (hzx.symm.trans hzy) hx
  · simp [hzx]
  · simp [hzy]
  · simp [hzx, hzy]

private theorem eval_coinBranch_advanceExec_zero (P : Protocol 1 Bool Bool Unit Bool)
    (κ : ℕ) (z : List Bool) :
    (advanceExec P pullDummyAdv ∅ coinBranchPullEnv 0 κ z).eval =
      (ProbComp.unifFin 1).eval.bind fun c =>
        if c = 0 then PMF.pure (some false) else PMF.pure none := by
  dsimp only [advanceExec]
  simp only [ProbComp.eval_bind]
  have hconst : ∀ {γ : Type} (p : ProbComp γ) (c : PMF (Option Bool))
      (f : γ → PMF (Option Bool)), (∀ s, f s = c) → p.eval.bind f = c := by
    intro _ p c f hf
    ext x
    simp [funext hf]
  exact hconst _ _ _ fun sA => hconst _ _ _ fun sP =>
    eval_coinBranch_advanceRunFrom_zero κ z (sA, sP)

private theorem eval_coinBranch_truncation_tight (κ : ℕ) (z : List Bool)
    (st : (execMachine pullQueryChainProto pullDummyAdv κ ∅).State) :
    let test : UCTest 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool) :=
      ⟨∅, coinBranchPullEnv, z⟩
    ProbComp.eval (advanceExec pullQueryChainProto pullDummyAdv ∅ coinBranchPullEnv 0 κ z)
        (some true) = 0 ∧
      ProbComp.eval (advanceExec pullQueryChainProto pullDummyAdv ∅ coinBranchPullEnv 1 κ z)
        (some true) = (1 / 2 : ℝ≥0∞) ∧
      ProbComp.eval (advanceExec pullQueryChainProto pullDummyAdv ∅ coinBranchPullEnv 0 κ z)
        none = (1 / 2 : ℝ≥0∞) ∧
      ProbComp.eval (advanceExec pullQueryChainProto pullDummyAdv ∅ coinBranchPullEnv 1 κ z)
        none = 0 ∧
      ProbComp.eval (Prod.fst <$> advanceRunFrom
          (execMachine pullQueryChainProto pullDummyAdv κ ∅) 0 (coinBranchPullEnv κ z) st)
          (some true) ≤
        ProbComp.eval (Prod.fst <$> advanceRunFrom
          (execMachine pullQueryChainProto pullDummyAdv κ ∅) 1 (coinBranchPullEnv κ z) st)
          (some true) ∧
      ProbComp.eval (Prod.fst <$> advanceRunFrom
          (execMachine pullQueryChainProto pullDummyAdv κ ∅) 1 (coinBranchPullEnv κ z) st)
          (some true) ≤
        ProbComp.eval (Prod.fst <$> advanceRunFrom
            (execMachine pullQueryChainProto pullDummyAdv κ ∅) 0 (coinBranchPullEnv κ z) st)
            (some true) +
          ProbComp.eval (Prod.fst <$> advanceRunFrom
            (execMachine pullQueryChainProto pullDummyAdv κ ∅) 0 (coinBranchPullEnv κ z) st)
            none ∧
      (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 1) test κ =
        ucGame pullQueryChainProto pullDummyAdv test κ) ∧
      Game.advantage
        (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 0) test κ)
        (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 1) test κ) =
        (1 / 2 : NNReal) ∧
      Game.succProbability
        (ucPullAdvanceTimeoutGame pullQueryChainProto pullDummyAdv (fun _ => 0) test κ) =
        (1 / 2 : NNReal) := by
  intro test
  have hNone1 : (advanceExec pullQueryChainProto pullDummyAdv ∅ coinBranchPullEnv 1 κ z).eval
      none = 0 :=
    eval_advanceExec_none_eq_zero_of_isQueryBounded pullQueryChainProto pullDummyAdv ∅
      coinBranchPullEnv κ z (isQueryBounded_coinBranchPullEnv κ z).2 (le_refl 1)
  have hMono := eval_advanceRunFrom_some_mono
    (execMachine pullQueryChainProto pullDummyAdv κ ∅) (Nat.zero_le 1) (coinBranchPullEnv κ z)
    st true
  have hAdd := eval_advanceRunFrom_some_le_add_none
    (execMachine pullQueryChainProto pullDummyAdv κ ∅) (Nat.zero_le 1) (coinBranchPullEnv κ z)
    st true
  have h0_eval := eval_coinBranch_advanceExec_zero pullQueryChainProto κ z
  have h1_eval : (advanceExec pullQueryChainProto pullDummyAdv ∅ coinBranchPullEnv 1 κ z).eval =
      (ProbComp.unifFin 1).eval.bind fun c =>
        if c = 0 then PMF.pure (some false) else PMF.pure (some true) := by
    dsimp only [advanceExec]
    simp only [ProbComp.eval_bind]
    have hconst : ∀ {γ : Type} (p : ProbComp γ) (c : PMF (Option Bool))
        (f : γ → PMF (Option Bool)), (∀ s, f s = c) → p.eval.bind f = c := by
      intro _ p c f hf
      ext x
      simp [funext hf]
    exact hconst _ _ _ fun sA => hconst _ _ _ fun sP =>
      eval_coinBranch_advanceRunFrom_one κ z (sA, sP)
  have hp0 : (advanceExec pullQueryChainProto pullDummyAdv ∅ coinBranchPullEnv 0 κ z).eval
      (some true) = 0 := by
    rw [h0_eval, eval_unifFin1_bind_branch (some false) none (some true) (by decide)]
    simp
  have hp1 : (advanceExec pullQueryChainProto pullDummyAdv ∅ coinBranchPullEnv 1 κ z).eval
      (some true) = (1 / 2 : ℝ≥0∞) := by
    rw [h1_eval, eval_unifFin1_bind_branch (some false) (some true) (some true) (by decide)]
    simp
  have hp0_none : (advanceExec pullQueryChainProto pullDummyAdv ∅ coinBranchPullEnv 0 κ z).eval
      none = (1 / 2 : ℝ≥0∞) := by
    rw [h0_eval, eval_unifFin1_bind_branch (some false) none none (by decide)]
    simp
  have hTimeout : Game.succProbability
      (ucPullAdvanceTimeoutGame pullQueryChainProto pullDummyAdv (fun _ => 0) test κ) =
      (1 / 2 : NNReal) := by
    dsimp only [Game.succProbability, ucPullAdvanceTimeoutGame, test]
    rw [ProbComp.eval_map, PMF.map_apply, tsum_eq_single (none : Option Bool)]
    · simp [hp0_none, ENNReal.toNNReal_ofNat]
    · intro x hx
      rcases x with _ | b <;> simp_all
  have hAdv_eq : Game.advantage
      (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 0) test κ)
      (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 1) test κ) =
      (1 / 2 : NNReal) := by
    have hL : Game.succProbability
        (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 0) test κ) = 0 := by
      dsimp only [Game.succProbability, ucPullAdvanceGame, test]
      rw [ProbComp.eval_map, PMF.map_apply, tsum_eq_single (some true)]
      · simp [hp0]
      · intro x hx
        rcases x with _ | b <;> simp_all
    have hR : Game.succProbability
        (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 1) test κ) =
        (1 / 2 : NNReal) := by
      dsimp only [Game.succProbability, ucPullAdvanceGame, test]
      rw [ProbComp.eval_map, PMF.map_apply, tsum_eq_single (some true)]
      · simp [hp1, ENNReal.toNNReal_ofNat]
      · intro x hx
        rcases x with _ | b <;> simp_all
    have hle := advantage_ucPullAdvanceGame_le_timeout pullQueryChainProto pullDummyAdv
      (fun _ => 0) (fun _ => 1) (fun _ => Nat.zero_le 1) test κ
    rw [Game.advantage, hL, hR] at hle ⊢
    have hEq : nnDist (0 : ℝ) (1 / 2) = 1 / 2 := by simp [nnDist_zero_left]
    exact le_antisymm (hTimeout ▸ hle) hEq.symm.le
  have hExact1 : ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 1) test κ =
      ucGame pullQueryChainProto pullDummyAdv test κ :=
    eval_advanceExec_eq_exec_of_isQueryBounded pullQueryChainProto pullDummyAdv ∅
      coinBranchPullEnv κ z (isQueryBounded_coinBranchPullEnv κ z).2 (le_refl 1)
  exact ⟨hp0, hp1, hp0_none, hNone1, hMono, hAdd, hExact1, hAdv_eq, hTimeout⟩

/-! ### Witness 2: Non-Reflexive Protocol Equivalence and `{Resource : Type*}` Transfers -/

private def pullFlipProto : Protocol 1 Bool Bool Unit Bool :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle
        | .inl (_, b) => fun s => pure (some b, !s)
        | .inr _ => fun s => pure (true, !s) }

private theorem closeProgram_corruptRouter_pullFlip_eq (κ : ℕ) (C : Finset (Fin 1))
    {β : Type}
    (netProg :
      ProbOracleComp (protocolSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)) β)
    (sF : (corruptRouter C (pullFlipProto κ C)).State) :
    (fun p : β × (corruptRouter C (pullFlipProto κ C)).State => (p.1, ())) <$>
        Machine.closeProgram
          ((corruptRouter C (pullFlipProto κ C)).runFrom netProg sF) =
      Machine.closeProgram ((corruptRouter C (pullQueryChainProto κ C)).runFrom netProg ()) := by
  induction netProg using OracleComp.induction generalizing sF with
  | pure b =>
    erw [Machine.runFrom_pure, Machine.runFrom_pure, Machine.closeProgram_pure,
      Machine.closeProgram_pure]
    rfl
  | query_bind u k ih =>
    rcases u with m | q
    · erw [machine_runFrom_sample, machine_runFrom_sample]
      rw [Machine.closeProgram_bind, Machine.closeProgram_bind, Machine.closeProgram_sample,
        map_bind]
      exact bind_congr fun a => ih a sF
    · erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query,
        Machine.closeProgram_bind, Machine.closeProgram_bind, map_bind]
      rcases q with ⟨i, b⟩ | qN
      · by_cases hi : i ∈ C
        · dsimp only [corruptRouter, StateT.run, pure, StateT.pure]
          simp only [hi, ↓reduceIte]
          erw [Machine.closeProgram_pure, pure_bind]
          exact ih none sF
        · dsimp only [corruptRouter, pullFlipProto, pullQueryChainProto, StateT.run]
          simp only [hi, ↓reduceIte]
          erw [Machine.closeProgram_pure, pure_bind]
          exact ih (some b) (!sF)
      · rcases qN with ⟨j, x⟩ | qBack
        · by_cases hj : j ∈ C
          · dsimp only [corruptRouter, routeNet, pullFlipProto, pullQueryChainProto, StateT.run]
            simp only [hj, ↓reduceIte]
            erw [Machine.closeProgram_pure, pure_bind]
            exact ih (Sum.inl (some x)) (!sF)
          · dsimp only [corruptRouter, routeNet, StateT.run, pure, StateT.pure]
            simp only [hj, ↓reduceIte]
            erw [Machine.closeProgram_pure, pure_bind]
            exact ih (Sum.inl none) sF
        · dsimp only [corruptRouter, routeNet, pullFlipProto, pullQueryChainProto, Functor.map,
            StateT.map, StateT.run, pure, StateT.pure]
          erw [pure_bind, Machine.closeProgram_pure, pure_bind]
          exact ih (Sum.inr true) (!sF)

private theorem closeProgram_execMachine_pullFlip_eq {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Bool Bool Unit Bool AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 1))
    {α : Type} (prog : ProbOracleComp (execSpec 1 Bool Bool AdvQ AdvR) α)
    (sA : (A κ C).State) (sP : (pullQueryChainProto κ C).State)
    (sF : (corruptRouter C (pullFlipProto κ C)).State) :
    Prod.fst <$> Machine.closeProgram
        ((execMachine pullFlipProto A κ C).runFrom prog (sA, sF)) =
      Prod.fst <$> Machine.closeProgram
        ((execMachine pullQueryChainProto A κ C).runFrom prog (sA, sP)) := by
  induction prog using OracleComp.induction generalizing sA sP sF with
  | pure a =>
    erw [Machine.runFrom_pure, Machine.runFrom_pure, Machine.closeProgram_pure,
      Machine.closeProgram_pure]
    rfl
  | query_bind u k ih =>
    rcases u with m | q
    · erw [machine_runFrom_sample, machine_runFrom_sample]
      rw [Machine.closeProgram_bind, Machine.closeProgram_bind, Machine.closeProgram_sample,
        map_bind]
      exact bind_congr fun a => ih a sA sP sF
    · rcases q with ⟨i, b⟩ | qA
      · erw [execMachine_runFrom_party, execMachine_runFrom_party]
        rw [Machine.closeProgram_bind, Machine.closeProgram_bind, map_bind]
        by_cases hi : i ∈ C
        · dsimp only [corruptRouter, StateT.run, pure, StateT.pure]
          simp only [hi, ↓reduceIte]
          erw [Machine.closeProgram_pure, pure_bind]
          exact ih none sA sP sF
        · rcases sP with ⟨⟩
          dsimp only [corruptRouter, pullFlipProto, pullQueryChainProto, StateT.run]
          simp only [hi, ↓reduceIte]
          erw [Machine.closeProgram_pure, pure_bind]
          exact ih (some b) sA () (!sF)
      · erw [execMachine_runFrom_adv_split, execMachine_runFrom_adv_split]
        rw [Machine.closeProgram_bind, Machine.closeProgram_bind, map_bind, map_bind]
        erw [← closeProgram_corruptRouter_pullFlip_eq κ C
          (liftNet (((A κ C).handle qA).run sA)) sF]
        have hbm : ∀ {γ δ ε : Type} (h : γ → δ) (m : ProbComp γ) (g : δ → ProbComp ε),
            ((h <$> m) >>= g) = (m >>= fun x => g (h x)) := by
          intro γ δ ε h m g
          rw [← bind_pure_comp, bind_assoc]
          simp
        erw [hbm]
        exact bind_congr fun x => ih x.1.1 x.1.2 () x.2

private theorem ucGame_pullFlip_eq_pullQueryChain {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Bool Bool Unit Bool AdvQ AdvR)
    (test : UCTest 1 Bool Bool AdvQ AdvR) (κ : ℕ) :
    ucGame pullFlipProto A test κ = ucGame pullQueryChainProto A test κ := by
  dsimp only [ucGame]
  rw [eval_exec_eq_bind_closeProgram, eval_exec_eq_bind_closeProgram]
  refine congrArg (PMF.bind (A κ test.corrupted).init.eval) (funext fun sA => ?_)
  dsimp only [pullFlipProto, pullQueryChainProto]
  rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_bind]
  exact congrArg ProbComp.eval
    (closeProgram_execMachine_pullFlip_eq A κ test.corrupted (test.env κ test.aux) sA () false)

private theorem pullFlip_transfers_nonreflexive :
    Game.IndistinguishableWithin
        (ucPullAdvanceGame pullFlipProto pullDummyAdv id)
        (ucGame pullFlipProto pullDummyAdv)
        (fun (κ : ℕ) (r : ULift ℕ) test =>
          (test.env κ test.aux).IsQueryBounded r.down ∧ r.down ≤ κ)
        (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (ucPullAdvanceGame pullFlipProto pullDummyAdv (fun _ => 1))
        (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 1))
        (fun (κ : ℕ) (r : ULift ℕ) test => (test.env κ test.aux).IsQueryBounded 1 ∧ r.down = 1)
        (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (ucPullAdvanceGame pullFlipProto pullDummyAdv (fun _ => 0))
        (ucPullAdvanceGame pullFlipProto pullDummyAdv (fun _ => 1))
        (fun (_ : ℕ) (_ : ULift ℕ) test => test = ⟨∅, coinBranchPullEnv, []⟩)
        (fun _ _ => (1 / 2 : NNReal)) ∧
      Game.IndistinguishableWithin
        (ucPullAdvanceGame pullFlipProto pullDummyAdv (fun _ => 2))
        (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 2))
        (fun κ qZ test => ucWithinCalls κ qZ test ∧ qZ ≤ 2)
        (fun _ _ => 0) ∧
      (Game.advantage
        (ucPullAdvanceGame pullFlipProto pullDummyAdv (fun _ => 2) ⟨∅, pullQueryChainEnv 2, []⟩ 1)
        (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 2)
          ⟨∅, pullQueryChainEnv 2, []⟩ 1) = 0) := by
  have hT1 : Game.IndistinguishableWithin
      (ucPullAdvanceGame pullFlipProto pullDummyAdv id)
      (ucGame pullFlipProto pullDummyAdv)
      (fun (κ : ℕ) (r : ULift ℕ) test => (test.env κ test.aux).IsQueryBounded r.down ∧ r.down ≤ κ)
      (fun _ _ => 0) := by
    refine ucPullAdvanceGame_indistinguishableWithin_ucGame pullFlipProto pullDummyAdv id id _ ?_
    intro κ r test ⟨hB, hle⟩
    exact ⟨(hB.mono hle), le_rfl⟩
  have hReal : Game.IndistinguishableWithin
      (ucGame pullFlipProto pullDummyAdv)
      (ucGame pullQueryChainProto pullDummyAdv)
      (fun (κ : ℕ) (r : ULift ℕ) test => (test.env κ test.aux).IsQueryBounded 1 ∧ r.down = 1)
      (fun _ _ => 0) := by
    intro κ r test _
    rw [ucGame_pullFlip_eq_pullQueryChain, Game.advantage_self]
  have hT2 : Game.IndistinguishableWithin
      (ucPullAdvanceGame pullFlipProto pullDummyAdv (fun _ => 1))
      (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 1))
      (fun (κ : ℕ) (r : ULift ℕ) test => (test.env κ test.aux).IsQueryBounded 1 ∧ r.down = 1)
      (fun _ _ => 0) := by
    refine ucPullAdvanceGame_indistinguishableWithin_of_ucGame (fun _ => 1) (fun _ => 1) ?_ hReal
    intro κ r test ⟨hB, _⟩
    exact ⟨hB, le_rfl⟩
  have hTau : Game.SuccWithin
      (ucPullAdvanceTimeoutGame pullFlipProto pullDummyAdv (fun _ => 0))
      (fun (_ : ℕ) (_ : ULift ℕ) test => test = ⟨∅, coinBranchPullEnv, []⟩)
      (fun _ _ => (1 / 2 : NNReal)) := by
    intro κ r test htest
    subst htest
    dsimp only [Game.succProbability, ucPullAdvanceTimeoutGame]
    rw [ProbComp.eval_map, PMF.map_apply, tsum_eq_single (none : Option Bool)]
    · rw [eval_coinBranch_advanceExec_zero pullFlipProto κ [],
        eval_unifFin1_bind_branch (some false) none none (by decide)]
      simp [ENNReal.toNNReal_ofNat]
    · intro x hx
      rcases x with _ | b <;> simp_all
  have hT3 : Game.IndistinguishableWithin
      (ucPullAdvanceGame pullFlipProto pullDummyAdv (fun _ => 0))
      (ucPullAdvanceGame pullFlipProto pullDummyAdv (fun _ => 1))
      (fun (_ : ℕ) (_ : ULift ℕ) test => test = ⟨∅, coinBranchPullEnv, []⟩)
      (fun _ _ => (1 / 2 : NNReal)) :=
    ucPullAdvanceGame_indistinguishableWithin_twoFuel pullFlipProto pullDummyAdv
      (fun _ => 0) (fun _ => 1) (fun _ => Nat.zero_le 1) hTau
  have hRealWithin : Game.IndistinguishableWithin
      (ucGame pullFlipProto pullDummyAdv)
      (ucGame pullQueryChainProto pullDummyAdv)
      ucWithinCalls (fun _ _ => 0) := by
    intro κ qZ test _
    rw [ucGame_pullFlip_eq_pullQueryChain, Game.advantage_self]
  have hT4 : Game.IndistinguishableWithin
      (ucPullAdvanceGame pullFlipProto pullDummyAdv (fun _ => 2))
      (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 2))
      (fun κ qZ test => ucWithinCalls κ qZ test ∧ qZ ≤ 2) (fun _ _ => 0) :=
    ucPullAdvanceGame_indistinguishableWithin_of_ucWithinCalls (fun _ => 2) hRealWithin
  have hConc : Game.advantage
      (ucPullAdvanceGame pullFlipProto pullDummyAdv (fun _ => 2) ⟨∅, pullQueryChainEnv 2, []⟩ 1)
      (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 2)
        ⟨∅, pullQueryChainEnv 2, []⟩ 1) = 0 := by
    have hle := hT4 1 2 ⟨∅, pullQueryChainEnv 2, []⟩
      ⟨(isQueryBounded_pullQueryChainEnv 2 1 []).1, le_rfl⟩
    exact le_antisymm hle bot_le
  exact ⟨hT1, hT2, hT3, hT4, hConc⟩

/-! ### Witness 3: Sharp `q`-vs-`(q - 1)` Fuel and `0`-Cost Coin-Collapse Separations -/

private theorem separation_queryChain_and_coinCollapse (κ : ℕ) (z : List Bool) :
    let qTest : UCTest 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool) :=
      ⟨{0}, pullQueryChainEnv 2, z⟩
    let cTest : UCTest 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool) :=
      ⟨{0}, pullCoinChainEnv 3, z⟩
    ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 1) qTest κ = PMF.pure false ∧
      ucPullAdvanceTimeoutGame pullQueryChainProto pullDummyAdv (fun _ => 1) qTest κ =
        PMF.pure true ∧
      ¬ Game.IndistinguishableWithin
        (ucGame pullQueryChainProto pullDummyAdv)
        (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 1))
        (fun κ qZ test => ucWithinCalls κ qZ test) (fun _ _ => (1 / 2 : NNReal)) ∧
      ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 0) cTest κ = PMF.pure true ∧
      Game.advantage
        (ucGame pullQueryChainProto pullDummyAdv cTest κ)
        (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 0) cTest κ) = 0 ∧
      ¬ Game.IndistinguishableWithin
        (ucGame pullQueryChainProto pullDummyAdv)
        (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 0))
        (fun κ qZ test => ucWithinCalls κ qZ test) (fun _ _ => (1 / 2 : NNReal)) := by
  intro qTest cTest
  have hQEval := eval_ucPullAdvanceGame_pullQueryChain_lt pullDummyAdv {0} (fun _ => 1) 2 κ z
    (by omega)
  have hQAdv := advantage_ucPullAdvance_pullQueryChain_eq_one pullDummyAdv {0} (fun _ => 1) 2 κ z
    (by omega)
  have hNotQ : ¬ Game.IndistinguishableWithin
      (ucGame pullQueryChainProto pullDummyAdv)
      (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 1))
      (fun κ qZ test => ucWithinCalls κ qZ test) (fun _ _ => (1 / 2 : NNReal)) :=
    Game.IndistinguishableWithin.not_of_lt κ 2 qTest
      (isQueryBounded_pullQueryChainEnv 2 κ z).1 (by rw [hQAdv]; norm_num)
  have hCoinEval := eval_ucPullAdvanceGame_pullCoinChain_eq_pure_true pullDummyAdv {0} 3
    (fun _ => 0) κ z
  have hCoinGame : ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 0) cTest κ =
      ucGame pullQueryChainProto pullDummyAdv cTest κ :=
    eval_advanceExec_eq_exec_of_isQueryBounded pullQueryChainProto pullDummyAdv {0}
      (pullCoinChainEnv 3) κ z (isQueryBounded_pullCoinChainEnv 3 κ z).2 (le_refl 0)
  have hCoinAdv : Game.advantage
      (ucGame pullQueryChainProto pullDummyAdv cTest κ)
      (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 0) cTest κ) = 0 := by
    rw [hCoinGame, Game.advantage_self]
  let cqTest : UCTest 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool) :=
    ⟨{0}, pullCoinPlusQueryEnv 3, z⟩
  have hCQAdv := advantage_ucPullAdvance_pullCoinPlusQuery_eq_one pullDummyAdv {0} 3 κ z
  have hNotCQ : ¬ Game.IndistinguishableWithin
      (ucGame pullQueryChainProto pullDummyAdv)
      (ucPullAdvanceGame pullQueryChainProto pullDummyAdv (fun _ => 0))
      (fun κ qZ test => ucWithinCalls κ qZ test) (fun _ _ => (1 / 2 : NNReal)) :=
    Game.IndistinguishableWithin.not_of_lt κ 4 cqTest
      (isQueryBounded_pullCoinPlusQueryEnv 3 κ z).1 (by rw [hCQAdv]; norm_num)
  exact ⟨hQEval.1, hQEval.2, hNotQ, hCoinEval, hCoinAdv, hNotCQ⟩

end CslibFrontierTests.Crypto.ConcreteUcPullAdvance
