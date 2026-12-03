/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Statistical closeness of machine runs

Two closed machines that answer every query with close distributions give close runs. This is the
statistical counterpart of `Machine.runFrom_intertwine`: instead of equal activations from related
states, each activation may move the two runs apart by a bounded amount, and the bounds add up
along the run. The amount is measured by a *budget* on the states of the first machine: an
activation from a state with budget `b` must leave the runs `b`-close whenever the rest of the run
is close by the budget of the state it reaches.

The typical use replaces an exact sampler by an approximate one, for instance exact uniform
exponents by `PrimeOrderGroupFamily.sampleExp`. If every path of a run draws at most `N` times and
each draw is `ε`-close, the budget `ε * (number of draws still possible)` gives `N * ε`-close runs,
for every program, with no call bound on the program.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.closeTo_closeEval_runFrom_bind`: runs from related states,
  followed by continuations that are close by the budget, are close by the budget of the start
  state.
* `Cslib.Crypto.Protocols.UC.Machine.closeTo_eval_run`: closeness of `Machine.run`, including the
  initial states.
-/

public section

namespace Cslib.Crypto.Protocols.UC

namespace Machine

open Cslib.Probability
open scoped ENNReal

variable {ιE : Type} {E : ιE → Type} {α β : Type}

private theorem runFrom_query_inl' (M : Machine OracleSpec.empty E) (k : ℕ) (s : M.State) :
    M.runFrom (OracleComp.query (.inl k)) s =
      (fun a => (a, s)) <$> ProbOracleComp.sample (ProbComp.unifFin k) :=
  (OracleComp.run_interpret_query M.handler (.inl k) s).trans
    ((StateT.run_lift _ s).trans (bind_pure_comp _ _))

/-- **Statistical closeness of runs.** Let `R` relate the states of two closed machines and let
`budget` bound, at each state of `M₁`, how far the rest of a run may move the two machines apart.
Suppose every activation from related states keeps the runs `budget`-close whenever the rest of
the run is close by the budget of the states it reaches. Then running any program from related
states, followed by continuations that are close by the budget, gives distributions that are close
by the budget of the start state. -/
theorem closeTo_closeEval_runFrom_bind (M₁ M₂ : Machine OracleSpec.empty E)
    (R : M₁.State → M₂.State → Prop) (budget : M₁.State → ℝ≥0∞)
    (prog : ProbOracleComp E α) (s₁ : M₁.State) (s₂ : M₂.State) (hR : R s₁ s₂)
    (f : α × M₁.State → PMF β) (g : α × M₂.State → PMF β)
    (hfg : ∀ a s₁' s₂', R s₁' s₂' → CloseTo (f (a, s₁')) (g (a, s₂')) (budget s₁'))
    (hstep : ∀ (q : ιE) (s₁' : M₁.State) (s₂' : M₂.State)
      (k₁ : E q × M₁.State → PMF β) (k₂ : E q × M₂.State → PMF β), R s₁' s₂' →
      (∀ r s₁'' s₂'', R s₁'' s₂'' → CloseTo (k₁ (r, s₁'')) (k₂ (r, s₂'')) (budget s₁'')) →
      CloseTo ((closeEval ((M₁.handle q).run s₁')).bind k₁)
        ((closeEval ((M₂.handle q).run s₂')).bind k₂) (budget s₁')) :
    CloseTo ((closeEval (M₁.runFrom prog s₁)).bind f) ((closeEval (M₂.runFrom prog s₂)).bind g)
      (budget s₁) := by
  induction prog using OracleComp.induction generalizing s₁ s₂ with
  | pure a =>
    simp only [runFrom_pure, closeEval_pure, PMF.pure_bind]
    exact hfg a s₁ s₂ hR
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rw [runFrom_bind M₁, runFrom_bind M₂, closeEval_bind, closeEval_bind, PMF.bind_bind,
      PMF.bind_bind]
    rcases q with k | q
    · rw [runFrom_query_inl' M₁, runFrom_query_inl' M₂, closeEval_map, closeEval_map,
        PMF.bind_map, PMF.bind_map]
      exact CloseTo.bind_right _ fun a _ => ih a s₁ s₂ hR
    · erw [runFrom_query, runFrom_query]
      exact hstep q s₁ s₂ _ _ hR fun r s₁'' s₂'' hR' => ih r s₁'' s₂'' hR'

/-- The law of `M.run prog`: sample the initial state, run `prog`, and keep its result. -/
theorem eval_run (M : Machine OracleSpec.empty E) (prog : ProbOracleComp E α) :
    (M.run prog).eval =
      M.init.eval.bind fun s => (closeEval (M.runFrom prog s)).bind fun x => PMF.pure x.fst := by
  simp only [run, link, closeProgram_bind, closeProgram_sample, ProbComp.eval_bind,
    closeProgram_map, ProbComp.eval_map, closeEval, PMF.map]
  rfl

/-- **Statistical closeness of `Machine.run`.** If the initial states are close by `δ` whenever
the runs from related states are close by the budget, and every activation satisfies the step
condition of `closeTo_closeEval_runFrom_bind`, then the two runs of any program are `δ`-close. -/
theorem closeTo_eval_run (M₁ M₂ : Machine OracleSpec.empty E)
    (R : M₁.State → M₂.State → Prop) (budget : M₁.State → ℝ≥0∞) (δ : ℝ≥0∞)
    (prog : ProbOracleComp E α)
    (hinit : ∀ (k₁ : M₁.State → PMF α) (k₂ : M₂.State → PMF α),
      (∀ s₁ s₂, R s₁ s₂ → CloseTo (k₁ s₁) (k₂ s₂) (budget s₁)) →
      CloseTo (M₁.init.eval.bind k₁) (M₂.init.eval.bind k₂) δ)
    (hstep : ∀ (q : ιE) (s₁' : M₁.State) (s₂' : M₂.State)
      (k₁ : E q × M₁.State → PMF α) (k₂ : E q × M₂.State → PMF α), R s₁' s₂' →
      (∀ r s₁'' s₂'', R s₁'' s₂'' → CloseTo (k₁ (r, s₁'')) (k₂ (r, s₂'')) (budget s₁'')) →
      CloseTo ((closeEval ((M₁.handle q).run s₁')).bind k₁)
        ((closeEval ((M₂.handle q).run s₂')).bind k₂) (budget s₁')) :
    CloseTo (M₁.run prog).eval (M₂.run prog).eval δ := by
  rw [eval_run, eval_run]
  exact hinit _ _ fun s₁ s₂ hR =>
    closeTo_closeEval_runFrom_bind M₁ M₂ R budget prog s₁ s₂ hR _ _
      (fun _ _ _ _ => (CloseTo.refl _).mono zero_le) hstep

end Machine

end Cslib.Crypto.Protocols.UC
