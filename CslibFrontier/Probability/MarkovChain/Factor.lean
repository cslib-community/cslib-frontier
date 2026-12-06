/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Spectral
import CslibFrontier.Probability.PMF.Expect

/-!
# Factors of Markov chains

A map of state spaces exhibits a chain as a factor when pushing each step forward along the map
gives the corresponding step of the factor chain. The same map relates the lazy chains and their
powers, sends stationary laws to stationary laws, and preserves weighted transition sums when the
weight on the original states is pulled back along the map.

## Main definitions

* `Cslib.Probability.MarkovChain.Factor`: a map relating the one-step kernels of two chains.

## Main results

* `Cslib.Probability.MarkovChain.Factor.lazy` and `Cslib.Probability.MarkovChain.Factor.pow`:
  the same map relates lazy chains and powers.
* `Cslib.Probability.MarkovChain.Factor.isStationary`: stationary laws push forward.
* `Cslib.Probability.MarkovChain.Factor.sum_energy`: weighted transition sums agree.
-/

public section

namespace Cslib.Probability.MarkovChain

/-- `Kv` is the factor of `K` along `f`: its step from `f x` is the image of the step of `K` from
`x`. -/
@[expose] def Factor {α β : Type*} (K : MarkovChain α) (Kv : MarkovChain β) (f : α → β) : Prop :=
  ∀ x, Kv (f x) = (K x).map f

namespace Factor

variable {α β : Type*} {K : MarkovChain α} {Kv : MarkovChain β} {f : α → β}

/-- A factor map also intertwines the lazy chains. -/
theorem lazy (h : Factor K Kv f) : Factor K.lazy Kv.lazy f := fun x => by
  ext w
  rw [MarkovChain.lazy_apply_eq, h x, ← PMF.pure_map, PMF.map_apply, PMF.map_apply,
    PMF.map_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  congr 1
  funext a
  rw [MarkovChain.lazy_apply_eq]
  split_ifs <;> simp

/-- A factor map also intertwines the powers of the chains. -/
theorem pow (h : Factor K Kv f) : ∀ j : ℕ, Factor (K ^ j) (Kv ^ j) f
  | 0 => fun x => by simp [PMF.pure_map]
  | j + 1 => fun x => by
    rw [pow_succ_apply', pow_succ_apply', h x, PMF.bind_map, PMF.map_bind]
    congr 1
    funext y
    exact (pow h j y)

/-- The image of a stationary law is stationary for the factor chain. -/
theorem isStationary (h : Factor K Kv f) {μ : PMF α} (hK : K.IsStationary μ) :
    Kv.IsStationary (μ.map f) := by
  change (μ.map f).bind Kv = μ.map f
  rw [PMF.bind_map]
  have : (Kv ∘ f) = fun x => (K x).map f := funext h
  rw [this, ← PMF.map_bind]
  exact congrArg (PMF.map f) hK

/-- A weighted transition sum for the factor chain equals the original chain's sum with the
weight pulled back along the factor map. -/
theorem sum_energy [Fintype α] [Fintype β] (h : Factor K Kv f) (μ : PMF α)
    (F : β → β → ℝ) :
    ∑ v, ∑ w, ((μ.map f) v).toReal * (Kv v w).toReal * F v w =
      ∑ x, ∑ y, (μ x).toReal * (K x y).toReal * F (f x) (f y) := by
  have e1 : ∀ v, ∑ w, ((μ.map f) v).toReal * (Kv v w).toReal * F v w =
      ((μ.map f) v).toReal * ∑ w, (Kv v w).toReal * F v w := fun v => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  simp only [e1]
  rw [Cslib.Probability.PMF.sum_map_mul μ f fun v => ∑ w, (Kv v w).toReal * F v w]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h x, Cslib.Probability.PMF.sum_map_mul (K x) f (F (f x)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

end Factor

end Cslib.Probability.MarkovChain
