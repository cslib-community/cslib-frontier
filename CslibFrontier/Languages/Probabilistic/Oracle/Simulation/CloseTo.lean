/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo

/-!
# Approximate oracle replacement for query-bounded `ProbOracleComp.runWith`

When two stateful PMF oracles stay within statistical distance `ε` on every query and oracle state,
running any `Q`-query-bounded `ProbOracleComp` with `ProbOracleComp.runWith` against them keeps the
joint `(output, finalState)` distributions within `Q * ε`.

## Main results

* `Cslib.ProbOracleComp.closeTo_runWith_of_isQueryBounded`: `Q * ε` statistical-distance bound for
  replacing a stateful oracle across a `Q`-query-bounded `ProbOracleComp`.
-/

public section

namespace Cslib.ProbOracleComp

open Probability OracleComp
open scoped ENNReal

/-- Adaptive statistical-distance bound for replacing one stateful PMF oracle by another across a
`Q`-query-bounded `ProbOracleComp`, retaining both the return value and final oracle state. -/
theorem closeTo_runWith_of_isQueryBounded {Query S β : Type} {spec : Query → Type}
    {o₁ o₂ : (q : Query) → StateT S PMF (spec q)} {ε : ℝ≥0∞}
    (hstep : ∀ q s, CloseTo (o₁ q s) (o₂ q s) ε)
    {comp : ProbOracleComp spec β} {Q : ℕ} (hQ : comp.IsQueryBounded Q) (s : S) :
    CloseTo (runWith o₁ comp s) (runWith o₂ comp s) (Q * ε) := by
  have hsim := OracleComp.closeTo_run_interpret_simulation
    (Sum.elim (fun _ : ℕ => 0) (fun _ : Query => 1))
    (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o₁)
    (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o₂)
    PMF.pure ε (fun q st => by
      cases q with
      | inl n =>
        simp only [Sum.elim_inl, Nat.cast_zero, zero_mul, sumHandler, StateT.lift, PMF.pure_map,
          Prod.mk.eta, PMF.bind_pure, PMF.pure_bind]
        exact (CloseTo.refl _).mono zero_le
      | inr q =>
        simp only [Sum.elim_inr, Nat.cast_one, one_mul, sumHandler, PMF.pure_map,
          Prod.mk.eta, PMF.bind_pure, PMF.pure_bind]
        exact hstep q st)
    comp hQ s
  simp only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind] at hsim
  rwa [runWith_eq_run_interpret, runWith_eq_run_interpret]

end Cslib.ProbOracleComp
