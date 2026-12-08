/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

import CslibFrontier.Crypto.Protocols.UC.MachineCloseness

/-!
# Tests for statistical closeness of machine runs

A machine that draws one value at its first query and answers every query with it. Replacing its
sampler by an `ε`-close one changes the run of every program, with any number of queries, by at
most `ε`, by `Machine.closeTo_eval_run` with the budget `ε` before the draw and `0` after it.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UCMachineCloseness

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal

/-- A machine that draws one value from `p` at its first query and answers every query with it. -/
def drawOnce {X : Type} (p : ProbComp X) : Machine OracleSpec.empty (fun _ : Unit => X) where
  State := Option X
  init := pure none
  handle _ := fun s =>
    match s with
    | none => do
      let x ← ProbOracleComp.sample p
      pure (x, some x)
    | some x => pure (x, some x)

/-- The remaining budget of `drawOnce`: `ε` before the draw and `0` after it. -/
def drawBudget {X : Type} (ε : ℝ≥0∞) : Option X → ℝ≥0∞
  | none => ε
  | some _ => 0

/-- Replacing the sampler of `drawOnce` by an `ε`-close one moves the run of every program by at
most `ε`, however many queries the program makes. -/
theorem closeTo_eval_run_drawOnce {X α : Type} {p₁ p₂ : ProbComp X} {ε : ℝ≥0∞}
    (hp : CloseTo p₁.eval p₂.eval ε) (prog : ProbOracleComp (fun _ : Unit => X) α) :
    CloseTo ((drawOnce p₁).run prog).eval ((drawOnce p₂).run prog).eval ε := by
  refine Machine.closeTo_eval_run (drawOnce p₁) (drawOnce p₂) (fun s₁ s₂ => s₁ = s₂)
    (drawBudget ε) ε prog (fun k₁ k₂ hk => ?_) fun q s₁ s₂ k₁ k₂ hR hk => ?_
  · simp only [drawOnce, ProbComp.eval_pure]
    erw [_root_.PMF.pure_bind, _root_.PMF.pure_bind]
    exact hk none none rfl
  · subst hR
    cases s₁ with
    | none =>
      simp only [drawOnce, StateT.run, Machine.closeEval_bind, Machine.closeEval_sample,
        Machine.closeEval_pure]
      erw [_root_.PMF.bind_bind, _root_.PMF.bind_bind]
      have h := CloseTo.bind (δ := 0)
        (f := fun x => (PMF.pure ((x, some x) : X × (drawOnce p₁).State)).bind k₁)
        (g := fun x => (PMF.pure ((x, some x) : X × (drawOnce p₂).State)).bind k₂) hp
        fun x _ => by
          erw [_root_.PMF.pure_bind, _root_.PMF.pure_bind]
          exact hk x (some x) (some x) rfl
      exact h.mono (by simp only [add_zero, drawBudget, le_refl])
    | some x =>
      simp only [drawOnce, StateT.run, Machine.closeEval_pure]
      erw [_root_.PMF.pure_bind, _root_.PMF.pure_bind]
      exact hk x (some x) (some x) rfl

end CslibFrontierTests.UCMachineCloseness
