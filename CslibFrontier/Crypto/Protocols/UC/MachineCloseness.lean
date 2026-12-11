/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.PMFSwap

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
* `Cslib.Crypto.Protocols.UC.Machine.closeTo_eval_run_of_kernel`: budgeted statistical closeness of
  `Machine.run` under a state-coupling kernel `μ : M₂.State → PMF M₁.State`.
* `Cslib.Crypto.Protocols.UC.Machine.closeTo_step_of_exact`: step discharge for
  `closeTo_eval_run_of_kernel` when an activation commutes exactly with the kernel.
-/

public section

namespace Cslib.Crypto.Protocols.UC

namespace Machine

open Cslib.Probability
open scoped ENNReal

variable {ιE : Type} {E : ιE → Type} {α β : Type}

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
    · rw [runFrom_query_inl M₁, runFrom_query_inl M₂, closeEval_map, closeEval_map,
        PMF.bind_map, PMF.bind_map]
      exact CloseTo.bind_right _ fun a _ => ih a s₁ s₂ hR
    · erw [runFrom_query, runFrom_query]
      exact hstep q s₁ s₂ _ _ hR fun r s₁'' s₂'' hR' => ih r s₁'' s₂'' hR'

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
  rw [eval_run_eq_bind_closeEval, eval_run_eq_bind_closeEval]
  exact hinit _ _ fun s₁ s₂ hR =>
    closeTo_closeEval_runFrom_bind M₁ M₂ R budget prog s₁ s₂ hR _ _
      (fun _ _ _ _ => (CloseTo.refl _).mono zero_le) hstep

private theorem closeTo_closeEval_runFrom_of_kernel
    (M₁ M₂ : Machine OracleSpec.empty E)
    (Inv : M₂.State → Prop) (μ : M₂.State → PMF M₁.State)
    (budget : M₂.State → ℝ≥0∞)
    (prog : ProbOracleComp E α) (s : M₂.State) (hs : Inv s)
    (f : α × M₁.State → PMF β) (g : α × M₂.State → PMF β)
    (hfg : ∀ a s', Inv s' → CloseTo ((μ s').bind fun t => f (a, t)) (g (a, s')) (budget s'))
    (hstep : ∀ (q : ιE) (s' : M₂.State)
      (k₁ : E q × M₁.State → PMF β) (k₂ : E q × M₂.State → PMF β), Inv s' →
      (∀ r s'', Inv s'' →
        CloseTo ((μ s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budget s'')) →
      CloseTo ((μ s').bind fun t => (closeEval ((M₁.handle q).run t)).bind k₁)
        ((closeEval ((M₂.handle q).run s')).bind k₂) (budget s')) :
    CloseTo ((μ s).bind fun t => (closeEval (M₁.runFrom prog t)).bind f)
      ((closeEval (M₂.runFrom prog s)).bind g) (budget s) := by
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    simp only [runFrom_pure, closeEval_pure, PMF.pure_bind]
    exact hfg a s hs
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    have hl : ((μ s).bind fun t =>
          (closeEval (M₁.runFrom (OracleComp.query q >>= cont) t)).bind f) =
        (μ s).bind fun t => (closeEval (M₁.runFrom (OracleComp.query q) t)).bind fun p =>
          (closeEval (M₁.runFrom (cont p.1) p.2)).bind f := by
      congr 1
      funext t
      rw [runFrom_bind, closeEval_bind, PMF.bind_bind]
    have hr : ((closeEval (M₂.runFrom (OracleComp.query q >>= cont) s)).bind g) =
        (closeEval (M₂.runFrom (OracleComp.query q) s)).bind fun p =>
          (closeEval (M₂.runFrom (cont p.1) p.2)).bind g := by
      rw [runFrom_bind, closeEval_bind, PMF.bind_bind]
    rw [hl, hr]
    rcases q with k | q
    · have hl1 (t : M₁.State) :
          closeEval (M₁.runFrom (OracleComp.query (Sum.inl k)) t) =
            (PMF.uniformOfFintype (Fin (k + 1))).map fun a => (a, t) := by
        rw [runFrom_query_inl, closeEval_map, closeEval_sample, ProbComp.eval_unifFin]
      have hr1 : closeEval (M₂.runFrom (OracleComp.query (Sum.inl k)) s) =
          (PMF.uniformOfFintype (Fin (k + 1))).map fun a => (a, s) := by
        rw [runFrom_query_inl, closeEval_map, closeEval_sample, ProbComp.eval_unifFin]
      have hl' : ((μ s).bind fun t =>
          (closeEval (M₁.runFrom (OracleComp.query (Sum.inl k)) t)).bind fun p =>
            (closeEval (M₁.runFrom (cont p.1) p.2)).bind f) =
          (PMF.uniformOfFintype (Fin (k + 1))).bind fun a =>
            (μ s).bind fun t => (closeEval (M₁.runFrom (cont a) t)).bind f := by
        simp only [hl1, PMF.bind_map]
        pmf_swap
      have hr' : ((closeEval (M₂.runFrom (OracleComp.query (Sum.inl k)) s)).bind fun p =>
            (closeEval (M₂.runFrom (cont p.1) p.2)).bind g) =
          (PMF.uniformOfFintype (Fin (k + 1))).bind fun a =>
            (closeEval (M₂.runFrom (cont a) s)).bind g := by
        rw [hr1, PMF.bind_map]
        rfl
      rw [hl', hr']
      exact CloseTo.bind_right _ fun a _ => ih a s hs
    · have hq1 (t : M₁.State) :
          M₁.runFrom (OracleComp.query (Sum.inr q)) t = (M₁.handle q).run t :=
        runFrom_query M₁ q t
      have hq2 : M₂.runFrom (OracleComp.query (Sum.inr q)) s = (M₂.handle q).run s :=
        runFrom_query M₂ q s
      simp only [hq1, hq2]
      exact hstep q s _ _ hs fun r s'' hs'' => ih r s'' hs''

/-- **Kernel statistical closeness of `Machine.run`.** If initial states satisfy
`M₁.init.eval = M₂.init.eval.bind μ`, every initial state in `M₂.init.eval.support` satisfies `Inv`
with `budget s ≤ δ`, and every activation keeps continuations `budget`-close under `μ`, then the
two runs of any program are `δ`-close. -/
theorem closeTo_eval_run_of_kernel
    (M₁ M₂ : Machine OracleSpec.empty E)
    (Inv : M₂.State → Prop) (μ : M₂.State → PMF M₁.State)
    (budget : M₂.State → ℝ≥0∞) (δ : ℝ≥0∞) (prog : ProbOracleComp E α)
    (hinit : M₁.init.eval = M₂.init.eval.bind μ)
    (hInv : ∀ s ∈ M₂.init.eval.support, Inv s ∧ budget s ≤ δ)
    (hstep : ∀ (q : ιE) (s' : M₂.State)
      (k₁ : E q × M₁.State → PMF α) (k₂ : E q × M₂.State → PMF α), Inv s' →
      (∀ r s'', Inv s'' →
        CloseTo ((μ s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budget s'')) →
      CloseTo ((μ s').bind fun t => (closeEval ((M₁.handle q).run t)).bind k₁)
        ((closeEval ((M₂.handle q).run s')).bind k₂) (budget s')) :
    CloseTo (M₁.run prog).eval (M₂.run prog).eval δ := by
  rw [eval_run_eq_bind_closeEval, eval_run_eq_bind_closeEval, hinit, PMF.bind_bind]
  refine CloseTo.bind_right _ fun s hs => ?_
  obtain ⟨hI, hle⟩ := hInv s hs
  have h := closeTo_closeEval_runFrom_of_kernel M₁ M₂ Inv μ budget prog s hI
    (PMF.pure ∘ Prod.fst) (PMF.pure ∘ Prod.fst)
    (fun a s' _ => by
      dsimp only [Function.comp_apply]
      rw [PMF.bind_const]
      exact (CloseTo.refl _).mono zero_le)
    hstep
  exact h.mono hle

/-- Discharge the step obligation of `closeTo_eval_run_of_kernel` when an activation commutes
exactly with the kernel `μ` while preserving `Inv` and not increasing `budget`. -/
theorem closeTo_step_of_exact
    {M₁ M₂ : Machine OracleSpec.empty E} {Inv : M₂.State → Prop} {μ : M₂.State → PMF M₁.State}
    {budget : M₂.State → ℝ≥0∞} {q : ιE} {s' : M₂.State}
    {k₁ : E q × M₁.State → PMF β} {k₂ : E q × M₂.State → PMF β}
    (heq : (μ s').bind (fun t => closeEval ((M₁.handle q).run t)) =
      (closeEval ((M₂.handle q).run s')).bind fun y => (μ y.2).map (y.1, ·))
    (hkeep : ∀ y ∈ (closeEval ((M₂.handle q).run s')).support,
      Inv y.2 ∧ budget y.2 ≤ budget s')
    (hk : ∀ r s'', Inv s'' →
      CloseTo ((μ s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budget s'')) :
    CloseTo ((μ s').bind fun t => (closeEval ((M₁.handle q).run t)).bind k₁)
      ((closeEval ((M₂.handle q).run s')).bind k₂) (budget s') := by
  rw [← PMF.bind_bind, heq, PMF.bind_bind]
  refine CloseTo.bind_right _ fun y hy => ?_
  rw [PMF.bind_map]
  obtain ⟨hI, hle⟩ := hkeep y hy
  exact (hk y.1 y.2 hI).mono hle

end Machine

end Cslib.Crypto.Protocols.UC
