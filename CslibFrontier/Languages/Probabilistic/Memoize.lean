/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# Evaluating and bounding memoized probabilistic programs

Evaluating a memoized program preserves the joint answer and cache distribution, and memoization
preserves query-call budgets. This is the probabilistic specialization of the generic monad-morphism
and budget rules for `memoize`.

## Main results

* `Cslib.ProbComp.eval_memoize`: evaluation commutes with a cached call.
* `Cslib.OracleComp.IsCostBounded.memoize`: cost-budget preservation for any memoized oracle
  computation.
* `Cslib.closeTo_memoize`: `CloseTo` congruence for pointwise-close sampler distributions.

## References

Specializes `IsMonadHom.map_memoize`, adapted from Foundations/Control/Monad/Memoize.lean on
the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

public section

universe u v

namespace Cslib.ProbComp

/-- Evaluate the underlying sampler, retaining the same answer and entire list cache. -/
@[simp] theorem eval_memoize {Key Value : Type} [BEq Key]
    (compute : Key → ProbComp Value) (key : Key) (cache : List (Key × Value)) :
    eval (memoize compute key cache) = memoize (fun q => eval (compute q)) key cache :=
  isMonadHom_eval.map_memoize compute key cache

end Cslib.ProbComp

namespace Cslib.OracleComp

/-- A memoized oracle computation stays within the cost budget of `compute key`. -/
theorem IsCostBounded.memoize {ι : Type u} {spec : OracleSpec.{u, v} ι} {cost : ι → ℕ}
    {Key Value : Type v} [BEq Key] (compute : Key → OracleComp spec Value)
    (key : Key) (cache : List (Key × Value)) {n : ℕ}
    (hn : IsCostBounded cost (compute key) n) :
    IsCostBounded cost (Cslib.memoize compute key cache) n := by
  cases h : cache.lookup key with
  | some v =>
    rw [Cslib.memoize_of_some _ _ _ _ h]
    exact IsCostBounded.pure (v, cache) n
  | none =>
    rw [Cslib.memoize_of_none _ _ _ h]
    exact hn.bind fun v => IsCostBounded.pure (v, (key, v) :: cache) 0

end Cslib.OracleComp

namespace Cslib

open Probability
open scoped ENNReal

/-- `CloseTo` congruence through `Cslib.memoize` for pointwise-close sampler distributions. -/
theorem closeTo_memoize {Key Value : Type} [BEq Key]
    (d₁ d₂ : Key → PMF Value) (k : Key) (cache : List (Key × Value)) {ε : ℝ≥0∞}
    (h : CloseTo (d₁ k) (d₂ k) ε) :
    CloseTo (memoize d₁ k cache) (memoize d₂ k cache) ε := by
  cases hlk : cache.lookup k with
  | some v =>
    rw [memoize_of_some _ _ _ _ hlk, memoize_of_some _ _ _ _ hlk]
    exact (CloseTo.refl _).mono zero_le
  | none =>
    rw [memoize_of_none _ _ _ hlk, memoize_of_none _ _ _ hlk]
    exact h.map fun v => (v, (k, v) :: cache)

end Cslib
