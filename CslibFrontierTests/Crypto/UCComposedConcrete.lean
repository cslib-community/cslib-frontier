/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.Concrete
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete-Security Tests for Composed UC Protocols (`ROCommitment`, `CoinTossing`,
  `OTPSecureChannel`, `ReceiverAnd`)

Exercises numerical concrete parameters, `5 * q + 4` composed query overhead, concrete DDH
reductions, zero-error concrete bounds, asymptotic bridges, and non-vacuity checks:

1. **`ROCommitment.Concrete`:**
   - 128-bit salt and 256-bit digest with `q = 2 ^ 30` queries gives concrete error
     `≤ 1 / (2 : ℝ≥0) ^ 98` via `roCommitDummy_advantage_le_of_queryBounded`.
   - Boundary cases `q = 0` and `q = 1` give `0` error; non-vacuity counterexample shows that
     for `saltBits = 0`, `outBits = 0`, `fcom` vs `roCommitProtocol` at `C = {0}` has advantage
     at least `1 / 2`, refuting a vacuous `0`-error claim (`not_roCommit_zero_error`).
2. **`CoinTossing.Concrete` (standalone & composed):**
   - Standalone `coinTossProtocol` satisfies `0`-error `Game.IndistinguishableWithin`.
   - End-to-end composed `ROCommitment -> CoinTossing` with `128`-bit salt, `256`-bit RO, and
     `q = 2 ^ 30` queries gives concrete error `≤ 1 / (2 : ℝ≥0) ^ 95` via
     `coinToss_roCommit_dummy_advantage_le` (absorbing into `5 * 2 ^ 30 + 4` inner queries).
   - End-to-end composed `CRSCommitment -> CoinTossing` on `d23` (`order = 11`) gives `0` on
     `C = {0, 1}`, `(11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ` on `C = {0}`, and `ε κ (T κ) + 7 / 2 ^ κ`
     on honest committer `0 ∉ C`.
3. **`OTPSecureChannel.Concrete` & `ReceiverAnd.Concrete`:**
   - Zero-error `Game.IndistinguishableWithin`, concrete `κ + 6` / `1`-call simulator bounds, and
     `RealizesWithin` / `Computational.EmulatesOn` bridges.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCComposedConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Concrete `ROCommitment` numerical bounds, boundaries, and non-vacuity -/

private def saltBits128 : ℕ → ℕ := fun _ => 128

private def outBits256 : ℕ → ℕ := fun _ => 256

example (κ : ℕ) :
    roCommitDummyConcreteError saltBits128 outBits256 κ 0 = 0 := by
  simp [roCommitDummyConcreteError]

example (κ : ℕ) :
    roCommitDummyConcreteError saltBits128 outBits256 κ 1 = 0 := by
  simp [roCommitDummyConcreteError]

example (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR)
    (κ : ℕ) (z : List Bool) (hZ : OracleComp.IsQueryBounded (Z κ z) (2 ^ 30)) :
    advantage (roCommitProtocol saltBits128 outBits256) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim saltBits128 outBits256) C Z κ z ≤
      1 / (2 : ℝ≥0) ^ 98 := by
  have hle := roCommitDummy_advantage_le_of_queryBounded saltBits128 outBits256 C hZ
  have herr : roCommitDummyConcreteError saltBits128 outBits256 κ (2 ^ 30) ≤
      1 / (2 : ℝ≥0) ^ 98 := by
    unfold roCommitDummyConcreteError saltBits128 outBits256
    refine max_le ?_ ?_ <;> rw [← NNReal.coe_le_coe] <;> push_cast <;>
      norm_num [Nat.choose_two_right]
  exact hle.trans herr

/-- Non-vacuity witness: with zero output bits (`outBits = 0`) and corrupted committer `C = {0}`,
a constant-5-call deterministic distinguishing environment collides `(false, 0)` and `(true, 0)`
at digest `0`, delivers commitment `0` (so `roCommitSim` extracts `true`), and opens `(false, 0)`:
the real protocol accepts `false` (`true` with prob `1`) while `roCommitSim` rejects (`false` with
prob `1`), refuting a false `0`-error concrete UC claim. -/
private def zeroOutRODistinguisher :
    Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 CommitmentInput CommitmentOutput
    ROCommitRoutedQ ROCommitRoutedR) (.inr (.inr (.inr (.inl (0, (false, 0))))))
  let _ ← ProbOracleComp.query (spec := execSpec 2 CommitmentInput CommitmentOutput
    ROCommitRoutedQ ROCommitRoutedR) (.inr (.inr (.inr (.inl (0, (true, 0))))))
  let _ ← ProbOracleComp.query (spec := execSpec 2 CommitmentInput CommitmentOutput
    ROCommitRoutedQ ROCommitRoutedR) (.inr (.inr (.inl (.deliverCommit 0))))
  let _ ← ProbOracleComp.query (spec := execSpec 2 CommitmentInput CommitmentOutput
    ROCommitRoutedQ ROCommitRoutedR) (.inr (.inr (.inl (.deliverOpen (false, 0)))))
  let r ← ProbOracleComp.query (spec := execSpec 2 CommitmentInput CommitmentOutput
    ROCommitRoutedQ ROCommitRoutedR) (.inl (1, .query))
  return decide (r = some (.opened false))

private theorem zeroOutRODistinguisher_bounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (zeroOutRODistinguisher κ z) 5 := by
  unfold zeroOutRODistinguisher
  refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 4) fun _ => ?_).mono
    (by omega)
  refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 3) fun _ => ?_).mono
    (by omega)
  refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 2) fun _ => ?_).mono
    (by omega)
  refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ => ?_).mono
    (by omega)
  refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 0) fun _ => ?_).mono
    (by omega)
  exact OracleComp.IsCostBounded.pure _ 0

private theorem dyadicSample_zero_eval (bits : ℕ → ℕ) (κ : ℕ) (h : bits κ = 0) :
    (dyadicSample bits κ).eval = PMF.pure 0 := by
  change ((ProbComp.unifFin (2 ^ bits κ - 1) >>= fun x => pure (x : ℕ)) : ProbComp ℕ).eval =
    PMF.pure 0
  revert h
  generalize bits κ = b
  rintro rfl
  simp only [Nat.pow_zero, ProbComp.eval_bind, ProbComp.eval_pure]
  have hu : (ProbComp.unifFin 0).eval = PMF.pure (0 : Fin 1) := by
    ext i; fin_cases i; simp [ProbComp.eval_unifFin]
  rw [hu, PMF.pure_bind]; rfl

private theorem runWith_query_bind {Query : Type} {spec : Query → Type} {State β : Type}
    (oracle : (q : Query) → State → PMF (spec q × State))
    (q : Query) (next : spec q → ProbOracleComp spec β) (s : State) :
    ProbOracleComp.runWith oracle (ProbOracleComp.query q >>= next) s =
      (oracle q s).bind fun x => ProbOracleComp.runWith oracle (next x.1) x.2 := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]

private theorem memoize_pure_none (q : ROCommitQuery) (c : List (ROCommitQuery × ℕ))
    (hl : c.lookup q = none) :
    memoize (fun _ => PMF.pure 0) q c = PMF.pure (0, (q, 0) :: c) := by
  simp only [memoize, hl]
  change (PMF.pure 0).bind (fun v => PMF.pure (v, (q, v) :: c)) = PMF.pure (0, (q, 0) :: c)
  rw [PMF.pure_bind]

private theorem memoize_pure_some (q : ROCommitQuery) (c : List (ROCommitQuery × ℕ)) (v : ℕ)
    (hl : c.lookup q = some v) :
    memoize (fun _ => PMF.pure 0) q c = PMF.pure (v, c) := by
  simp [memoize, hl]

private theorem closeEval_ideal_deliverCommit_zeroOut
    (cache : List (ROCommitQuery × ℕ)) (hfind : findPreimageBit cache 0 = some true) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim (fun _ => 0) (fun _ => 0)) 0
        {0}).handle (.inr (.inr (.inl (.deliverCommit 0))))).run
        ({ cache := cache, recState := .waiting, extracted := none }, .idle)) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR CommitmentOutput ROCommitFullNetR),
        ({ cache := cache, recState := .committed 0, extracted := some true },
          .active true { opened := false, recDelivered := true, openDelivered := false })) := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  erw [Machine.closeEval_comp_handle]
  simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, ↓reduceIte, StateT.run,
    Machine.liftRightProgram_bind, Machine.liftRightProgram_pure, hfind, Option.getD_some]
  erw [Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_ideal_queryNet_inl fcom 0 {0} 0 _ .idle]
  simp only [h0, ↓reduceIte, fcom, fcomVal, ValComState.stepInput, StateT.run, eq_self,
    ProbComp.eval_pure, PMF.pure_map]
  erw [PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_ideal_queryNet_inr fcom 0 {0} .deliverCommit]
  simp only [fcom, fcomVal, ValComState.stepBackdoor, ValComState.applyDeliverCommit,
    ValComState.committed, StateT.run, ProbComp.eval_pure, PMF.pure_map]
  erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem closeEval_ideal_deliverOpen_false_zeroOut
    (cache : List (ROCommitQuery × ℕ)) (sF : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim (fun _ => 0) (fun _ => 0)) 0
        {0}).handle (.inr (.inr (.inl (.deliverOpen (false, 0)))))).run
        ({ cache := cache, recState := .committed 0, extracted := some true }, sF)) =
      (memoize (fun _ => PMF.pure 0) (false, 0) cache).map fun (_, cache') =>
        ((.inr (.inl .ack) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ({ cache := cache', recState := .committed 0, extracted := some true }, sF)) := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  erw [Machine.closeEval_comp_handle]
  simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, ↓reduceIte, StateT.run,
    Machine.liftRightProgram_bind]
  erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_simROEval]
  simp only [dyadicSample_zero_eval (fun _ => 0) 0 rfl, PMF.map_bind, PMF.bind_map,
    Function.comp_apply]
  dsimp only [PMF.map]
  refine congrArg ((memoize (fun _ => PMF.pure 0) (false, 0) cache).bind) (funext fun p => ?_)
  -- after `if v = 0 ∧ some true = some false`, takes false branch
  simp only [Option.some.injEq, Bool.true_eq_false, and_false, ↓reduceIte,
    Machine.liftRightProgram_pure, Function.comp_apply]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
  rfl

private theorem eval_exec_zeroOut_real :
    (exec (roCommitProtocol (fun _ => 0) (fun _ => 0))
      (dummyAdversary 2 _ _) {0} zeroOutRODistinguisher 0 []).eval = PMF.pure true := by
  rw [exec_dummyAdversary, Cslib.Crypto.Protocols.SSP.eval_run_eq_runWith_of_pure_init _ _
    (closeEval_real_init _ _ 0 {0})]
  unfold zeroOutRODistinguisher
  erw [runWith_query_bind, closeEval_real_roParty]
  simp only [Finset.mem_singleton, ↓reduceIte, dyadicSample_zero_eval (fun _ => 0) 0 rfl]
  erw [memoize_pure_none (false, 0) [] rfl, PMF.pure_map, PMF.pure_bind]
  erw [runWith_query_bind, closeEval_real_roParty]
  simp only [Finset.mem_singleton, ↓reduceIte, dyadicSample_zero_eval (fun _ => 0) 0 rfl]
  erw [memoize_pure_none (true, 0) [((false, 0), 0)] (by decide), PMF.pure_map, PMF.pure_bind]
  erw [runWith_query_bind]
  erw [closeEval_real_plainNet_pure (fun _ => 0) (fun _ => 0) 0 {0} (.deliverCommit 0)
    (.idle, .waiting) (.idle, .committed 0) _ _ (by simp [roCommitHybrid, StateT.run]; rfl)]
  erw [PMF.pure_bind, runWith_query_bind]
  erw [closeEval_real_deliverOpen_query (fun _ => 0) (fun _ => 0) 0 {0} (by simp) .idle 0
    (false, 0) _ rfl (Or.inl (by simp))]
  simp only [dyadicSample_zero_eval (fun _ => 0) 0 rfl]
  erw [memoize_pure_some (false, 0) [((true, 0), 0), ((false, 0), 0)] 0 (by decide),
    PMF.pure_map, PMF.pure_bind]
  simp only [↓reduceIte]
  erw [runWith_query_bind]
  erw [closeEval_real_inl_pure (fun _ => 0) (fun _ => 0) 0 {0} (by simp) .query
    (.idle, .opened false) (.idle, .opened false) _ (some (.opened false))
    (by simp [roCommitHybrid, StateT.run])]
  erw [PMF.pure_bind, ProbOracleComp.runWith_pure]
  simp [PMF.pure_map]

private theorem eval_exec_zeroOut_ideal :
    (exec fcom.toProtocol (roCommitSim (fun _ => 0) (fun _ => 0))
      {0} zeroOutRODistinguisher 0 []).eval = PMF.pure false := by
  rw [exec, Cslib.Crypto.Protocols.SSP.eval_run_eq_runWith_of_pure_init _ _
    (closeEval_ideal_init _ _ 0 {0})]
  unfold zeroOutRODistinguisher
  erw [runWith_query_bind, closeEval_ideal_roParty]
  simp only [Finset.mem_singleton, ↓reduceIte, dyadicSample_zero_eval (fun _ => 0) 0 rfl]
  erw [memoize_pure_none (false, 0) [] rfl, PMF.pure_map, PMF.pure_bind]
  erw [runWith_query_bind, closeEval_ideal_roParty]
  simp only [Finset.mem_singleton, ↓reduceIte, dyadicSample_zero_eval (fun _ => 0) 0 rfl]
  erw [memoize_pure_none (true, 0) [((false, 0), 0)] (by decide), PMF.pure_map, PMF.pure_bind]
  erw [runWith_query_bind]
  erw [closeEval_ideal_deliverCommit_zeroOut _ (by rfl)]
  erw [PMF.pure_bind, runWith_query_bind, closeEval_ideal_deliverOpen_false_zeroOut]
  erw [memoize_pure_some (false, 0) [((true, 0), 0), ((false, 0), 0)] 0 (by decide)]
  erw [PMF.pure_map, PMF.pure_bind, runWith_query_bind]
  erw [closeEval_ideal_inl (fun _ => 0) (fun _ => 0) 0 {0} (by simp) .query]
  simp only [fcom, fcomVal, ValComState.stepInput, ValComState.receiverView, StateT.run,
    ProbComp.eval_pure]
  erw [PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure]
  simp [PMF.pure_map]

private theorem not_roCommit_zero_error :
    ¬ Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR)
        κ => (exec (roCommitProtocol (fun _ => 0) (fun _ => 0))
          (dummyAdversary 2 _ _) {0} Z κ []).eval)
      (fun Z κ => (exec fcom.toProtocol (roCommitSim (fun _ => 0) (fun _ => 0)) {0} Z κ []).eval)
      (fun κ q Z => OracleComp.IsQueryBounded (Z κ []) q) (fun _ _ => 0) := by
  intro h
  have hle : Game.advantage
      (exec (roCommitProtocol (fun _ => 0) (fun _ => 0))
        (dummyAdversary 2 _ _) {0} zeroOutRODistinguisher 0 []).eval
      (exec fcom.toProtocol (roCommitSim (fun _ => 0) (fun _ => 0))
        {0} zeroOutRODistinguisher 0 []).eval ≤ 0 :=
    h 0 5 zeroOutRODistinguisher (zeroOutRODistinguisher_bounded 0 [])
  rw [eval_exec_zeroOut_real, eval_exec_zeroOut_ideal] at hle
  simp [Game.advantage, Game.succProbability] at hle

/-! ### 2. Concrete `CoinTossing` & end-to-end composed `ROCommitment -> CoinTossing` -/

example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput Q R) κ =>
        (exec coinTossProtocol A C Z κ []).eval)
      (fun Z κ => (exec fcoin.toProtocol (compSim coinTossSim A) C Z κ []).eval)
      (fun κ (r : ℕ × ℕ) Z =>
        (∃ T : EnvParam → ℕ, ComputesOracleInTimeOn encEnvParam encBool T
          (fun e => ProbOracleComp.lowerWith (WordInterface.exec coinTossPartyPort control)
            e.replyBound (Z e.secParam e.aux)) ∧ T ⟨κ, r.1, []⟩ ≤ r.1) ∧
        Game.WithinQueries κ r.2 Z)
      (fun _ _ => 0) :=
  coinToss_indistinguishableWithin_timeAndQueries control A C

example (C : Finset (Fin 2))
    (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ ROCommitRoutedQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ ROCommitRoutedR)))
    (κ : ℕ) (z : List Bool) (hZ : OracleComp.IsQueryBounded (Z κ z) (2 ^ 30)) :
    advantage (compose coinTossHybrid (roCommitProtocol saltBits128 outBits256)) fcoin.toProtocol
      (dummyAdversary 2 _ _)
      (coinTossComposedDummySim (roCommitSim saltBits128 outBits256)) C Z κ z ≤
      1 / (2 : ℝ≥0) ^ 95 := by
  have hle := coinToss_roCommit_dummy_advantage_le saltBits128 outBits256 C hZ
  have herr : roCommitDummyConcreteError saltBits128 outBits256 κ (5 * 2 ^ 30 + 4) ≤
      1 / (2 : ℝ≥0) ^ 95 := by
    unfold roCommitDummyConcreteError saltBits128 outBits256
    refine max_le ?_ ?_ <;> rw [← NNReal.coe_le_coe] <;> push_cast <;>
      norm_num [Nat.choose_two_right]
  exact hle.trans herr

example :
    Realizes (compose coinTossHybrid
      (roCommitProtocol (fun κ => max 128 κ) (fun κ => max 256 κ))) fcoin := by
  exact coinToss_roCommit_realizes (Filter.Eventually.of_forall fun κ => le_max_right 128 κ)
    (Filter.Eventually.of_forall fun κ => le_max_right 256 κ)

/-! ### 3. End-to-end composed `CRSCommitment -> CoinTossing` on `d23` (`order = 11`) -/

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

example {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR) AdvQ AdvR) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) κ =>
        (exec (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23))) A {0, 1}
          Z κ []).eval)
      (fun Z κ =>
        (exec fcoin.toProtocol
          (compSim (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) A)
          {0, 1} Z κ []).eval)
      Game.WithinQueries (fun _ _ => 0) := by
  have h := coinToss_crsCommit_corrupt_indistinguishableWithin schnorrGroups (fun _ => d23) A
    {0, 1} (by decide) Game.WithinQueries
  simpa using h

example {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR) AdvQ AdvR) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) κ =>
        (exec (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23))) A {0}
          Z κ []).eval)
      (fun Z κ =>
        (exec fcoin.toProtocol
          (compSim (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) A)
          {0} Z κ []).eval)
      Game.WithinQueries
      (fun κ _ => (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  have h := coinToss_crsCommit_corrupt_indistinguishableWithin schnorrGroups (fun _ => d23) A
    {0} (by decide) Game.WithinQueries
  simpa [schnorrGroups, d23] using h

example {ε : ℕ → ℕ → ℝ≥0}
    (hddh : Game.IndistinguishableWithin
      (fun D κ => schnorrGroups.ddhRealGame (fun _ => PMF.pure d23) D κ)
      (fun D κ => schnorrGroups.ddhRandomGame (fun _ => PMF.pure d23) D κ)
      (CoinTossDDHWithinTime schnorrGroups (fun _ => d23)) ε)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR) AdvQ AdvR)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (draw : Computational.Sampler)
    (hZ : (absorbHybrid ∅ coinTossHybrid (absorbAdversary ∅ A Z)).IsPPT
      fcomPartyPort crsCommitRealNetPort)
    (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ κ,
      Game.advantage
        (Computational.sampled
          (exec (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23))) A ∅ Z)
          draw κ)
        (Computational.sampled
          (exec fcoin.toProtocol
            (compSim (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) A) ∅ Z)
          draw κ) ≤
        ε κ (T κ) + 7 / (2 : ℝ≥0) ^ κ := by
  have hd : ComputableInPolyTime (fun _ : ℕ => d23) encUnary schnorrGroups.encDesc :=
    ComputableInPolyTime.const d23
  obtain ⟨T, hT, hb⟩ :=
    coinToss_crsCommit_advantage_le_of_ddhWithin schnorrGroups hd hddh A ∅ Z draw hZ hdraw
  refine ⟨T, hT, fun κ => ?_⟩
  simpa using hb κ

/-! ### 4. Concrete `OTPSecureChannel` and `ReceiverAnd` -/

example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 SmtInput (List Bool) (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) Q R) κ =>
        (exec (compose (padProtocol .xor)
          (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol) A C Z κ []).eval)
      (fun Z κ =>
        (exec (fsmt PadScheme.xor.msgDom).toProtocol (compSim (padSimClean .xor) A) C Z κ []).eval)
      (fun κ (r : ℕ × ℕ) Z =>
        (∃ T : EnvParam → ℕ, ComputesOracleInTimeOn encEnvParam encBool T
          (fun e => ProbOracleComp.lowerWith (WordInterface.exec smtParty control)
            e.replyBound (Z e.secParam e.aux)) ∧ T ⟨κ, r.1, []⟩ ≤ r.1) ∧
        Game.WithinQueries κ r.2 Z)
      (fun _ _ => 0) :=
  xorPad_indistinguishableWithin_timeAndQueries control A C

example :
    RealizesWithin
      (compose (padProtocol .xor) (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol)
      (fsmt PadScheme.xor.msgDom) (compSimPoly (Polynomial.X + 6)) (fun _ _ _ => 0) :=
  xorPad_realizesWithin

example (κ : ℕ) (C : Finset (Fin 2)) :
    (ReceiverAnd.simulator κ C).IsBounded 1 :=
  receiverAnd_simulator_isBounded_one κ C

example :
    RealizesWithin (compose ReceiverAnd.inOT (fot Bool).toProtocol) ReceiverAnd.functionality
      (compSimPoly 1) (fun _ _ _ => 0) :=
  receiverAnd_realizesWithin

example {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (ideal : WordPort (RoutedNetQ 2 (SFEInput Bool) OTBackdoor)
      (RoutedNetR (SFEOutput Bool) OTBackdoorReply))
    (real : WordPort ReceiverAnd.NetQ ReceiverAnd.NetR) (ctl : WordPort Q R) :
    Computational.EmulatesOn party ctl
      ⟨real, fun _ => True, fun _ _ _ => True⟩
      ⟨ideal, fun _ => True, fun _ _ _ => True⟩
      (compose ReceiverAnd.inOT (fot Bool).toProtocol) ReceiverAnd.functionality.toProtocol :=
  receiverAnd_emulatesOn party ideal real ctl

end CslibFrontierTests.Crypto.UCComposedConcrete
