/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Exact Real-World Execution Laws for Plain-Model RO Protocols

This module establishes the exact real-world execution distributions against `dummyAdversary` at
`C = empty` for `PlainROProtocol` (`Defs.lean`), together with the exact complementarity identity
between `splitAgreeProb` and `splitDisagreeProb`.

## Main results

* `Cslib.Crypto.Protocols.UC.RO.eval_exec_real_honestROEnv`: exact real-world distribution law
  for `honestROEnv` matching `P.honestAgreeGame`.
* `Cslib.Crypto.Protocols.UC.RO.eval_exec_real_splitViewROEnv`: exact real-world distribution law
  for `splitViewROEnv` matching `P.splitDisagreeGame`.
* `Cslib.Crypto.Protocols.UC.RO.eval_exec_real_predictROEnv`: exact real-world distribution law
  for `predictROEnv` matching `P.splitAgreeGame`.
* `Cslib.Crypto.Protocols.UC.RO.splitAgreeProb_add_splitDisagreeProb`: exact identity
  `P.splitAgreeProb + P.splitDisagreeProb = 1`.
-/

namespace Cslib.Crypto.Protocols.UC.RO

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Real-world step and schedule lemmas -/

private def plainROSt {Query Value S0 S1 Msg : Type} (P : PlainROProtocol Query Value S0 S1 Msg)
    (κ : ℕ) (s0 : S0) (s1 : S1) :
    (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).State :=
  (s0, s1)

private theorem runFrom_plain_inl {Query Value S0 S1 Msg α : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) (i : Fin 2) (x : Query)
    (k : Option Value → ProbOracleComp
      (execSpec 2 Query Value (RoutedNetQ 2 Query (PlainRONetQ Msg))
        (RoutedNetR Value (Option Msg))) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (queryParty i x >>= k) (plainROSt P κ s0 s1)) =
      if i = 0 then
        (P.onInput0 κ x s0).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k p.1) (plainROSt P κ p.2 s1))
      else
        (P.onInput1 κ x s1).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k p.1) (plainROSt P κ s0 p.2)) := by
  rw [queryParty, Machine.closeEval_runFrom_query_bind,
    corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
  have hstep : Machine.closeEval
      (((P.toProtocol κ ∅).handle (Sum.inl (i, x))).run (plainROSt P κ s0 s1)) =
    if i = 0 then (P.onInput0 κ x s0).eval.bind fun p => PMF.pure (p.1, plainROSt P κ p.2 s1)
    else (P.onInput1 κ x s1).eval.bind fun p => PMF.pure (p.1, plainROSt P κ s0 p.2) := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, PlainROProtocol.toProtocol, plainROSt, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
    · simp only [hi, ↓reduceIte, PlainROProtocol.toProtocol, plainROSt, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_bind (P.onInput0 κ x s0).eval _ _).trans
      (congrArg (PMF.bind _) (funext fun p => PMF.pure_bind (p.1, plainROSt P κ p.2 s1) _))
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_bind (P.onInput1 κ x s1).eval _ _).trans
      (congrArg (PMF.bind _) (funext fun p => PMF.pure_bind (p.1, plainROSt P κ s0 p.2) _))

private theorem runFrom_plain_inr {Query Value S0 S1 Msg α : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) (nq : PlainRONetQ Msg)
    (k : RoutedNetR Value (Option Msg) → ProbOracleComp
      (execSpec 2 Query Value (RoutedNetQ 2 Query (PlainRONetQ Msg))
        (RoutedNetR Value (Option Msg))) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (queryAdv (.inr nq) >>= k) (plainROSt P κ s0 s1)) =
      match nq with
      | .step0To1 =>
        (P.send0 κ s0).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr p.1)) (plainROSt P κ p.2 s1))
      | .deliverTo1 m =>
        (P.recv1 κ m s1).eval.bind fun s1' =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr none)) (plainROSt P κ s0 s1'))
      | .step1To0 =>
        (P.send1 κ s1).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr p.1)) (plainROSt P κ s0 p.2))
      | .deliverTo0 m =>
        (P.recv0 κ m s0).eval.bind fun s0' =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr none)) (plainROSt P κ s0' s1)) := by
  rw [queryAdv, Machine.closeEval_runFrom_query_bind]
  have hstep : Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle
        (Sum.inr (Sum.inr nq))).run (plainROSt P κ s0 s1)) =
    match nq with
    | .step0To1 =>
      (P.send0 κ s0).eval.bind fun p => PMF.pure (Sum.inr p.1, plainROSt P κ p.2 s1)
    | .deliverTo1 m =>
      (P.recv1 κ m s1).eval.bind fun s1' => PMF.pure (Sum.inr none, plainROSt P κ s0 s1')
    | .step1To0 =>
      (P.send1 κ s1).eval.bind fun p => PMF.pure (Sum.inr p.1, plainROSt P κ s0 p.2)
    | .deliverTo0 m =>
      (P.recv0 κ m s0).eval.bind fun s0' => PMF.pure (Sum.inr none, plainROSt P κ s0' s1) := by
    refine (closeEval_corruptRouter_inr_inr (∅ : Finset (Fin 2)) (P.toProtocol κ ∅) nq
      (s0, s1)).trans ?_
    cases nq <;>
      simp only [PlainROProtocol.toProtocol, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    all_goals rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  cases nq <;> simp only [PMF.bind_bind, PMF.pure_bind]

private theorem runFrom_runHonestSched {Query Value S0 S1 Msg α : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) (sched : List RORelayDir)
    (k : Unit → ProbOracleComp
      (execSpec 2 Query Value (RoutedNetQ 2 Query (PlainRONetQ Msg))
        (RoutedNetR Value (Option Msg))) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (runHonestSched Query Value Msg sched >>= k) (plainROSt P κ s0 s1)) =
      (runDirectSched P κ sched s0 s1).eval.bind fun p =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k ()) (plainROSt P κ p.1 p.2)) := by
  induction sched generalizing s0 s1 with
  | nil =>
    simp only [runHonestSched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      simp only [runHonestSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s0'⟩ => ?_)
      cases m? with
      | none => exact ih s0' s1
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s1' => ih s0' s1')
    | toParty0 =>
      simp only [runHonestSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s1'⟩ => ?_)
      cases m? with
      | none => exact ih s0 s1'
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s0' => ih s0' s1')

private theorem runFrom_runVirtual1Sched {Query Value S0 S1 Msg α : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) (sched : List RORelayDir)
    (k : S1 → ProbOracleComp
      (execSpec 2 Query Value (RoutedNetQ 2 Query (PlainRONetQ Msg))
        (RoutedNetR Value (Option Msg))) α)
    (s0 : S0) (s1Real s1Virt : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (runVirtual1Sched P κ sched s1Virt >>= k) (plainROSt P κ s0 s1Real)) =
      (runDirectSched P κ sched s0 s1Virt).eval.bind fun p =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k p.2) (plainROSt P κ p.1 s1Real)) := by
  induction sched generalizing s0 s1Virt with
  | nil =>
    simp only [runVirtual1Sched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      simp only [runVirtual1Sched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s0'⟩ => ?_)
      cases m? with
      | none => exact ih s0' s1Virt
      | some m =>
        dsimp only
        rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s1' => ih s0' s1')
    | toParty0 =>
      simp only [runVirtual1Sched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [Machine.closeEval_runFrom_sample_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s1'⟩ => ?_)
      cases m? with
      | none => exact ih s0 s1'
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s0' => ih s0' s1')

private theorem runFrom_runVirtual0Sched {Query Value S0 S1 Msg α : Type}
    (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ) (sched : List RORelayDir)
    (k : S0 → ProbOracleComp
      (execSpec 2 Query Value (RoutedNetQ 2 Query (PlainRONetQ Msg))
        (RoutedNetR Value (Option Msg))) α)
    (s0Real s0Virt : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (runVirtual0Sched P κ sched s0Virt >>= k) (plainROSt P κ s0Real s1)) =
      (runDirectSched P κ sched s0Virt s1).eval.bind fun p =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k p.1) (plainROSt P κ s0Real p.2)) := by
  induction sched generalizing s0Virt s1 with
  | nil =>
    simp only [runVirtual0Sched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      simp only [runVirtual0Sched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [Machine.closeEval_runFrom_sample_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s0'⟩ => ?_)
      cases m? with
      | none => exact ih s0' s1
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s1' => ih s0' s1')
    | toParty0 =>
      simp only [runVirtual0Sched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s1'⟩ => ?_)
      cases m? with
      | none => exact ih s0Virt s1'
      | some m =>
        dsimp only
        rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s0' => ih s0' s1')

/-! ### Exact real-world execution laws -/

/-- Exact real-world execution law of `honestROEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty`. -/
public theorem eval_exec_real_honestROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : ℕ → List RORelayDir)
    (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (honestROEnv Query Value Msg preSched midSched q) κ z).eval =
      P.honestAgreeGame κ (preSched κ) (midSched κ) (q κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ; pure (plainROSt P κ s0 s1)) from rfl]
  simp only [PlainROProtocol.honestAgreeGame, honestROEnv, ProbComp.eval_bind, PMF.bind_bind,
    ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun s0 => congrArg (PMF.bind _) (funext fun s1 => ?_))
  refine (PMF.pure_bind (plainROSt P κ s0 s1) _).trans ?_
  change (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom _
    (plainROSt P κ s0 s1))).map Prod.fst = _
  rw [runFrom_runHonestSched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨s0', s1'⟩ => ?_)
  rw [runFrom_plain_inl]
  simp only [↓reduceIte, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨v0?, s0''⟩ => ?_)
  rw [runFrom_runHonestSched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
  rw [runFrom_plain_inl]
  simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem eval_splitView_phase1 {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : List RORelayDir)
    (q : Query) (κ : ℕ) (s0Real : S0) (s1Real : S1) (v0? : Option Value) :
    (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
      (do
        let s0Virt ← ProbOracleComp.sample (P.init0 κ)
        let s0Virt ← runVirtual0Sched P κ preSched s0Virt
        let p ← ProbOracleComp.sample (P.onInput0 κ q s0Virt)
        let _ ← runVirtual0Sched P κ midSched p.2
        let v1? ← queryParty 1 q
        pure (decide (v0?.isNone ∨ v0? ≠ v1?)))
      (plainROSt P κ s0Real s1Real))).map Prod.fst =
    (P.init0 κ).eval.bind fun s0Virt =>
      (runDirectSched P κ preSched s0Virt s1Real).eval.bind fun p =>
        (P.onInput0 κ q p.1).eval.bind fun r =>
          (runDirectSched P κ midSched r.2 p.2).eval.bind fun t =>
            (P.onInput1 κ q t.2).eval.bind fun u =>
              PMF.pure (decide (v0?.isNone ∨ v0? ≠ u.1)) := by
  rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun s0Virt => ?_)
  rw [runFrom_runVirtual0Sched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨s0', s1'⟩ => ?_)
  rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s0''⟩ => ?_)
  rw [runFrom_runVirtual0Sched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
  rw [runFrom_plain_inl]
  simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

/-- Exact real-world execution law of `splitViewROEnv` against `P.toProtocol` and `dummyAdversary`
at `C = empty`: identical to `P.splitDisagreeGame`. -/
public theorem eval_exec_real_splitViewROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : ℕ → List RORelayDir)
    (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (splitViewROEnv P preSched midSched q) κ z).eval =
      P.splitDisagreeGame κ (preSched κ) (midSched κ) (q κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ; pure (plainROSt P κ s0 s1)) from rfl]
  simp only [PlainROProtocol.splitDisagreeGame, PlainROProtocol.party0Out,
    PlainROProtocol.party1Out, splitViewROEnv, ProbComp.eval_bind, PMF.bind_bind,
    ProbComp.eval_pure, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun s0 => ?_)
  have hinner (s1Real : S1) :
      (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (do
          let s1Virt ← ProbOracleComp.sample (P.init1 κ)
          let _ ← runVirtual1Sched P κ (preSched κ) s1Virt
          let v0? ← queryParty 0 (q κ)
          let s0Virt ← ProbOracleComp.sample (P.init0 κ)
          let s0Virt ← runVirtual0Sched P κ (preSched κ) s0Virt
          let p ← ProbOracleComp.sample (P.onInput0 κ (q κ) s0Virt)
          let _ ← runVirtual0Sched P κ (midSched κ) p.2
          let v1? ← queryParty 1 (q κ)
          pure (decide (v0?.isNone ∨ v0? ≠ v1?)))
        (plainROSt P κ s0 s1Real))).map Prod.fst =
      (P.init1 κ).eval.bind fun s1Virt =>
        (runDirectSched P κ (preSched κ) s0 s1Virt).eval.bind fun p0 =>
          (P.onInput0 κ (q κ) p0.1).eval.bind fun q0 =>
            (P.init0 κ).eval.bind fun s0Virt =>
              (runDirectSched P κ (preSched κ) s0Virt s1Real).eval.bind fun p1 =>
                (P.onInput0 κ (q κ) p1.1).eval.bind fun r1 =>
                  (runDirectSched P κ (midSched κ) r1.2 p1.2).eval.bind fun t1 =>
                    (P.onInput1 κ (q κ) t1.2).eval.bind fun u1 =>
                      PMF.pure (decide (q0.1.isNone ∨ q0.1 ≠ u1.1)) := by
    rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun s1Virt => ?_)
    rw [runFrom_runVirtual1Sched, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨s0', _⟩ => ?_)
    rw [runFrom_plain_inl]
    simp only [↓reduceIte, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun ⟨v0?, s0''⟩ =>
      eval_splitView_phase1 P (preSched κ) (midSched κ) (q κ) κ s0'' s1Real v0?)
  refine (congrArg (PMF.bind _) (funext hinner)).trans ?_
  rw [PMF.bind_comm (P.init1 κ).eval (P.init1 κ).eval]
  refine congrArg (PMF.bind _) (funext fun s1Virt => ?_)
  rw [PMF.bind_comm (P.init1 κ).eval]
  refine congrArg (PMF.bind _) (funext fun p0 => ?_)
  rw [PMF.bind_comm (P.init1 κ).eval]
  refine congrArg (PMF.bind _) (funext fun q0 => ?_)
  exact PMF.bind_comm (P.init1 κ).eval (P.init0 κ).eval _

/-- Exact real-world execution law of `predictROEnv` against `P.toProtocol` and `dummyAdversary`
at `C = empty`: identical to `P.splitAgreeGame`. -/
public theorem eval_exec_real_predictROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : ℕ → List RORelayDir)
    (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (predictROEnv P preSched midSched q) κ z).eval =
      P.splitAgreeGame κ (preSched κ) (midSched κ) (q κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ; pure (plainROSt P κ s0 s1)) from rfl]
  simp only [PlainROProtocol.splitAgreeGame, PlainROProtocol.party0Out, predictROEnv,
    ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun s0 => ?_)
  have hinner (s1Real : S1) :
      (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (do
          let v1Sim? ← ProbOracleComp.sample (P.party1Out κ (preSched κ) (midSched κ) (q κ))
          let s1Virt ← ProbOracleComp.sample (P.init1 κ)
          let _ ← runVirtual1Sched P κ (preSched κ) s1Virt
          let v0? ← queryParty 0 (q κ)
          pure (decide (v1Sim?.isSome ∧ v0? = v1Sim?)))
        (plainROSt P κ s0 s1Real))).map Prod.fst =
      (P.init1 κ).eval.bind fun s1Virt =>
        (runDirectSched P κ (preSched κ) s0 s1Virt).eval.bind fun p0 =>
          (P.onInput0 κ (q κ) p0.1).eval.bind fun q0 =>
            (P.party1Out κ (preSched κ) (midSched κ) (q κ)).eval.bind fun v1Sim? =>
              PMF.pure (decide (q0.1.isSome ∧ q0.1 = v1Sim?)) := by
    rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
    have hbody (v1Sim? : Option Value) :
        (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
          (do
            let s1Virt ← ProbOracleComp.sample (P.init1 κ)
            let _ ← runVirtual1Sched P κ (preSched κ) s1Virt
            let v0? ← queryParty 0 (q κ)
            pure (decide (v1Sim?.isSome ∧ v0? = v1Sim?)))
          (plainROSt P κ s0 s1Real))).map Prod.fst =
        (P.init1 κ).eval.bind fun s1Virt =>
          (runDirectSched P κ (preSched κ) s0 s1Virt).eval.bind fun p0 =>
            (P.onInput0 κ (q κ) p0.1).eval.bind fun q0 =>
              PMF.pure (decide (q0.1.isSome ∧ q0.1 = v1Sim?)) := by
      rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun s1Virt => ?_)
      rw [runFrom_runVirtual1Sched, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨s0', _⟩ => ?_)
      rw [runFrom_plain_inl]
      simp only [↓reduceIte, PMF.map_bind, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map]
      refine congrArg (PMF.bind _) (funext fun ⟨v0?, _⟩ => ?_)
      congr 1
      cases v0? <;> cases v1Sim? <;> simp [eq_comm]
    simp_rw [hbody]
    rw [PMF.bind_comm _ (P.init1 κ).eval]
    refine congrArg (PMF.bind _) (funext fun s1Virt => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun p0 => ?_)
    exact PMF.bind_comm _ _ _
  exact (congrArg (PMF.bind _) (funext hinner)).trans (PMF.bind_const _ _)

/-- Exact complementarity of `splitAgreeProb` and `splitDisagreeProb`. -/
public theorem splitAgreeProb_add_splitDisagreeProb {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : PlainROProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List RORelayDir) (q : Query) :
    P.splitAgreeProb κ preSched midSched q + P.splitDisagreeProb κ preSched midSched q = 1 := by
  have hcomp : P.splitDisagreeGame κ preSched midSched q =
      (P.splitAgreeGame κ preSched midSched q).map (!·) := by
    simp only [PlainROProtocol.splitDisagreeGame, PlainROProtocol.splitAgreeGame,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    refine congrArg (PMF.bind _) (funext fun v0? => congrArg (PMF.bind _) (funext fun v1? => ?_))
    congr 1
    cases v0? <;> cases v1? <;> simp
  have hfail : P.splitDisagreeProb κ preSched midSched q =
      Game.failProbability (P.splitAgreeGame κ preSched midSched q) := by
    rw [PlainROProtocol.splitDisagreeProb, hcomp, Game.succProbability, Game.failProbability]
    congr 1
    rw [PMF.map_apply, tsum_eq_single false]
    · simp
    · intro b hb
      cases b
      · exact absurd rfl hb
      · simp
  rw [hfail, PlainROProtocol.splitAgreeProb, Game.succProbability_add_failProbability]

end Cslib.Crypto.Protocols.UC.RO
