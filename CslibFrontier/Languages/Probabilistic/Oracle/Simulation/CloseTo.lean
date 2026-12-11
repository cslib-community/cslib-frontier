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

* `Cslib.ProbOracleComp.closeTo_runWith_map_of_isQueryBounded`: `Q * ε` statistical-distance bound
  for replacing a stateful oracle under a deterministic state map `f : S₁ → S₂` across a
  `Q`-query-bounded `ProbOracleComp`.
* `Cslib.ProbOracleComp.closeTo_runWith_of_isQueryBounded`: the `id`-state case, retaining both
  the return value and final oracle state.
-/

public section

namespace Cslib.ProbOracleComp

open Probability OracleComp
open scoped ENNReal

/-- Adaptive statistical-distance bound for replacing a stateful PMF oracle `o₁` by `o₂` under
a deterministic state map `f : S₁ → S₂` across a `Q`-query-bounded `ProbOracleComp`, mapping the
final oracle state through `f`. -/
theorem closeTo_runWith_map_of_isQueryBounded {Query S₁ S₂ β : Type} {spec : Query → Type}
    (o₁ : (q : Query) → StateT S₁ PMF (spec q))
    (o₂ : (q : Query) → StateT S₂ PMF (spec q))
    (f : S₁ → S₂) (ε : ℝ≥0∞)
    (hstep : ∀ q st, CloseTo ((o₁ q st).map (fun x => (x.1, f x.2))) (o₂ q (f st)) ε)
    {comp : ProbOracleComp spec β} {Q : ℕ} (hQ : comp.IsQueryBounded Q) (s : S₁) :
    CloseTo ((runWith o₁ comp s).map (fun x => (x.1, f x.2)))
      (runWith o₂ comp (f s)) (Q * ε) := by
  have hsim := OracleComp.closeTo_run_interpret_simulation
    (Sum.elim (fun _ : ℕ => 0) (fun _ : Query => 1))
    (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o₁)
    (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o₂)
    (fun st => PMF.pure (f st)) ε
    (fun q st => by
      cases q with
      | inl n =>
        simp only [Sum.elim_inl, Nat.cast_zero, zero_mul, sumHandler, StateT.lift,
          PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_map,
          PMF.pure_bind]
        exact (CloseTo.refl _).mono zero_le
      | inr q =>
        simp only [Sum.elim_inr, Nat.cast_one, one_mul, sumHandler, PMF.pure_map, PMF.pure_bind]
        simpa only [← PMF.bind_pure_comp, Function.comp_def] using hstep q st)
    comp hQ s
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  simpa only [PMF.pure_map, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def] using hsim

/-- Adaptive statistical-distance bound for replacing one stateful PMF oracle by another across a
`Q`-query-bounded `ProbOracleComp`, retaining both the return value and final oracle state. -/
theorem closeTo_runWith_of_isQueryBounded {Query S β : Type} {spec : Query → Type}
    {o₁ o₂ : (q : Query) → StateT S PMF (spec q)} {ε : ℝ≥0∞}
    (hstep : ∀ q s, CloseTo (o₁ q s) (o₂ q s) ε)
    {comp : ProbOracleComp spec β} {Q : ℕ} (hQ : comp.IsQueryBounded Q) (s : S) :
    CloseTo (runWith o₁ comp s) (runWith o₂ comp s) (Q * ε) := by
  have h := closeTo_runWith_map_of_isQueryBounded o₁ o₂ id ε
    (fun q st => by
      rw [show (fun x : spec q × S => (x.1, id x.2)) = id from funext fun ⟨_, _⟩ => rfl,
        PMF.map_id]
      exact hstep q st)
    hQ s
  rw [show (fun x : β × S => (x.1, id x.2)) = id from funext fun ⟨_, _⟩ => rfl,
    PMF.map_id] at h
  exact h

end Cslib.ProbOracleComp
