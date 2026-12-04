/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Security
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# Statistical error under independent repetition

Independent repetitions add their all-events statistical-distance bounds. The sample space
may be infinite, including encoded cryptographic transcripts. Deterministic postprocessing
then uses `CloseTo.map`.

## Main results

* `Cslib.Probability.CloseTo.iid`: independent product distributions.
* `Cslib.Probability.CloseTo.iid_replicate`: ideal independent draws versus repeated programs.
* `Cslib.Probability.CloseTo.eval_replicate`: repeated probabilistic programs.
* `Cslib.Probability.CloseTo.eval_mapM`: list traversals of pointwise `ε`-close programs.
-/

public section

namespace Cslib.Probability.CloseTo

open scoped ENNReal

/-- `k` independent draws from `ε`-close distributions are `(k * ε)`-close, without finiteness
assumptions on the sample space. -/
theorem iid {α : Type} {μ ν : PMF α} {ε : ℝ≥0∞} (h : CloseTo μ ν ε) (k : ℕ) :
    CloseTo (PMF.iid μ k) (PMF.iid ν k) (k * ε) := by
  rw [← PMF.piFin_const, ← PMF.piFin_const]
  exact CloseTo.piFin fun _ => h

/-- `k` independent draws from `μ` collected as a list are `(k * ε)`-close to
`OracleComp.replicate k prog` whenever `μ` is `ε`-close to `ProbComp.eval prog`. -/
theorem iid_replicate {α : Type} {μ : PMF α} {prog : ProbComp α} {ε : ℝ≥0∞}
    (h : CloseTo μ (ProbComp.eval prog) ε) (k : ℕ) :
    CloseTo ((PMF.iid μ k).map List.ofFn) (ProbComp.eval (OracleComp.replicate k prog))
      (k * ε) := by
  rw [ProbComp.eval_replicate_iid]
  exact (h.iid k).map List.ofFn

/-- `k` independent runs of two `ProbComp` programs whose single-run laws are `ε`-close are
`(k * ε)`-close. -/
theorem eval_replicate {α : Type} {prog₁ prog₂ : ProbComp α} {ε : ℝ≥0∞}
    (h : CloseTo (ProbComp.eval prog₁) (ProbComp.eval prog₂) ε) (k : ℕ) :
    CloseTo (ProbComp.eval (OracleComp.replicate k prog₁))
      (ProbComp.eval (OracleComp.replicate k prog₂)) (k * ε) := by
  rw [ProbComp.eval_replicate_iid]
  exact h.iid_replicate k

/-- Traversing a list `l` with two pointwise `ε`-close programs yields `(l.length * ε)`-close
evaluation distributions. -/
theorem eval_mapM {α β : Type} (p₁ p₂ : α → ProbComp β) (ε : ℝ≥0∞)
    (h : ∀ x, CloseTo (ProbComp.eval (p₁ x)) (ProbComp.eval (p₂ x)) ε) :
    ∀ l : List α, CloseTo (ProbComp.eval (l.mapM p₁)) (ProbComp.eval (l.mapM p₂)) (l.length * ε)
  | [] => by simp
  | x :: l => by
    simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, List.length_cons]
    have hbind := (h x).bind
      (f := fun y => (ProbComp.eval (l.mapM p₁)).bind fun ys => PMF.pure (y :: ys))
      (g := fun y => (ProbComp.eval (l.mapM p₂)).bind fun ys => PMF.pure (y :: ys))
      fun y _ => (eval_mapM p₁ p₂ ε h l).bind_left fun ys => PMF.pure (y :: ys)
    refine hbind.mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

end Cslib.Probability.CloseTo
