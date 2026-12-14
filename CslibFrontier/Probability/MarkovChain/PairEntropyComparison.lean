/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.ObservableEntropy
import CslibFrontier.Probability.MarkovChain.PairLaw

/-!
# Comparing the conditional entropies of two pair laws

Two symmetric pair laws with the same first marginal describe reversible steps from
the same starting distribution. Compare their conditional entropies by testing squared
distance on every placement in a family without ports. For the physical walk, the
chain rule bounds each additional step by its conditional entropy.

## Main results

* `conditionalEntropy_le_of_pair_comparison` gives the unlabelled comparison for pair laws.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 7.3, application of Theorem 5.1 to
  the padded pair laws.
-/

public section

namespace Cslib.Probability.MarkovChain

open Cslib.Probability.PMF

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompleteCAT0Space (X i)]
  {V : Type} [Fintype V]

omit [Fintype V] in
private theorem pair_mass (μ : PMF (V × V)) (x y : V) :
    (μ.map Prod.fst x).toReal * (conditionalSnd μ x y).toReal = (μ (x, y)).toReal := by
  rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]

/-- A comparison of mean squared distances for every placement controls the entropy of
a demand step given its start in terms of that of a physical step. -/
theorem conditionalEntropy_le_of_pair_comparison (hno : ¬RotationMap.HasPorts X)
    (μ ν : PMF (V × V)) (hμ : ∀ x y, μ (x, y) = μ (y, x)) (hν : ∀ x y, ν (x, y) = ν (y, x))
    (hm : ν.map Prod.fst = μ.map Prod.fst) {β : ℝ} (hβ : 1 ≤ β)
    (hcomp : ∀ i (g : V → X i),
      ∑ p, (ν p).toReal * dist (g p.1) (g p.2) ^ 2 ≤
        β * ∑ p, (μ p).toReal * dist (g p.1) (g p.2) ^ 2) :
    conditionalEntropy ν ≤ 3 * 10 ^ 13 * β * (1 + conditionalEntropy μ) := by
  have hstat := bind_conditionalSnd_of_symm μ hμ
  have hstep : labelStep (μ.map Prod.fst) (conditionalSnd ν) id = ν := by
    rw [← hm]
    exact bind_conditionalSnd ν
  rw [← hstep]
  apply conditionalEntropy_le_of_reversible_of_blockEntropy_le hno _ (conditionalSnd μ) _
    hstat _ hβ _ id (M₀ := Real.logb 2 (Fintype.card V))
  · intro n
    rw [conditionalEntropy_eq_sum, mul_comm, add_comm]
    exact blockEntropy_le _ _ hstat id n
  · intro x y
    rw [← hm, pair_mass, pair_mass, hν]
  · intro i g
    have hd (x y : V) :
        (μ.map Prod.fst x).toReal * (conditionalSnd ν x y).toReal = (ν (x, y)).toReal := by
      rw [← hm, pair_mass]
    simp only [hd, pair_mass]
    simpa only [Fintype.sum_prod_type] using hcomp i g

end Cslib.Probability.MarkovChain
