/-
Copyright (c) 2026 Samuel Schlesinger, Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
public import CslibFrontier.Probability.PMF

/-!
# Discrete distributions and the standard simplex

`ofStdSimplex` takes a finitely supported simplex point to a probability mass function. On a
finite type, `toStdSimplex` recovers the real weights of any PMF, and `ofRealWeights` accepts
a normalized real weight vector directly.
-/

public section

namespace Cslib.Probability.PMF

open Convexity

/-- The finitely supported distribution whose probabilities are the weights of a point of the
standard simplex on an arbitrary type `I`. -/
@[expose] noncomputable def ofStdSimplex {I : Type*} (p : StdSimplex ℝ I) : PMF I :=
  PMF.ofFinset (fun i => ENNReal.ofReal (p.weights i)) p.weights.support
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => p.weights_nonneg i]
      exact (congrArg ENNReal.ofReal p.total).trans ENNReal.ofReal_one)
    (fun i hi => by rw [Finsupp.notMem_support_iff.mp hi, ENNReal.ofReal_zero])

@[simp] theorem ofStdSimplex_apply {I : Type*} (p : StdSimplex ℝ I) (i : I) :
    ofStdSimplex p i = ENNReal.ofReal (p.weights i) :=
  rfl

/-- The probability of `i` under `ofStdSimplex p` is the weight of `i` in `p`. -/
theorem toReal_ofStdSimplex {I : Type*} (p : StdSimplex ℝ I) (i : I) :
    (ofStdSimplex p i).toReal = p.weights i :=
  ENNReal.toReal_ofReal (p.weights_nonneg i)

/-- Every distribution obtained from `StdSimplex` has finite support. -/
theorem finite_support_ofStdSimplex {I : Type*} (p : StdSimplex ℝ I) :
    (ofStdSimplex p).support.Finite :=
  p.weights.support.finite_toSet.subset fun i hi => by
    contrapose hi
    rw [PMF.mem_support_iff, not_not, ofStdSimplex_apply,
      Finsupp.notMem_support_iff.mp hi, ENNReal.ofReal_zero]

variable {I : Type*} [Fintype I]

/-- The point of the standard simplex whose weights are the probabilities of a distribution on a
finite type. -/
@[expose] noncomputable def toStdSimplex (μ : PMF I) : StdSimplex ℝ I :=
  .ofFintype (fun i => (μ i).toReal) (fun _ => ENNReal.toReal_nonneg) (sum_toReal μ)

/-- The weight of `i` in `toStdSimplex μ` is the probability of `i`, as a real number. -/
@[simp] theorem weights_toStdSimplex (μ : PMF I) (i : I) :
    (toStdSimplex μ).weights i = (μ i).toReal :=
  rfl

/-- Passing from a distribution to the simplex and back returns the distribution. -/
@[simp] theorem ofStdSimplex_toStdSimplex (μ : PMF I) : ofStdSimplex (toStdSimplex μ) = μ :=
  PMF.ext fun i => by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top μ i), ← weights_toStdSimplex]
    rfl

/-- The law of a nonnegative real weight vector of total mass one on a finite type. -/
noncomputable def ofRealWeights {w : I → ℝ} (h : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) : PMF I :=
  ofStdSimplex (.ofFintype w h.1 h.2)

theorem ofRealWeights_apply {w : I → ℝ} (h : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (i : I) :
    ofRealWeights h i = ENNReal.ofReal (w i) := by
  rw [ofRealWeights, ofStdSimplex_apply, StdSimplex.weights_ofFintype]

@[simp] theorem ofRealWeights_toReal {w : I → ℝ} (h : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (i : I) :
    (ofRealWeights h i).toReal = w i := by
  rw [ofRealWeights_apply, ENNReal.toReal_ofReal (h.1 i)]

theorem mem_support_ofRealWeights_iff {w : I → ℝ}
    (h : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (i : I) : i ∈ (ofRealWeights h).support ↔ 0 < w i := by
  rw [← PMF.apply_pos_iff, ofRealWeights_apply, ENNReal.ofReal_pos]

end Cslib.Probability.PMF
