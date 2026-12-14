/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseReachability
import CslibFrontier.Foundations.Probability.BoundedPrefix

/-!
# Coverage of independent reverse reachable sets

For a seed set fixed before sampling, the number of hits concentrates around
the sample size times its normalized influence. The bound allows a common upper
bound on the hit probability across several seed sets.

## Main results

* `IndependentCascadeModel.measure_rrCoverage_deviation` bounds both tails for a fixed sample size.
-/

public section

namespace Cslib.GameTheory.Network.IndependentCascadeModel

open Finset MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
  {G : Digraph V} (IC : IndependentCascadeModel G) [DecidableRel G.Adj]

/-- The mean hit indicator under the single-sample law, for use in concentration bounds. -/
theorem integral_rrHit (S : Finset V) :
    (∫ Z, (if (S ∩ Z).Nonempty then (1 : ℝ) else 0) ∂IC.rrLaw.toMeasure) =
      IC.influence S / Fintype.card V := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let A := {Z : Finset V | (S ∩ Z).Nonempty}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  rw [IC.influence_eq_card_mul_rr_hit, mul_div_cancel_left₀ _ hn,
    ← IC.rrLaw.toMeasure_apply_eq_toOuterMeasure_apply hA]
  simpa only [A, Set.indicator, Pi.one_apply, Set.mem_ofPred_eq, measureReal_def] using
    (integral_indicator_one (μ := IC.rrLaw.toMeasure) hA)

/-- Two-sided coverage bound for a fixed seed set and independent RR samples.
The positive scale `a` may exceed the hit probability, including when that probability is zero. -/
theorem measure_rrCoverage_deviation (S : Finset V) {J : ℕ} (hJ : 0 < J)
    {a η : ℝ} (ha : 0 < a) (hp : IC.influence S / Fintype.card V ≤ a)
    (hη : 0 < η) (hη' : η ≤ 1) :
    (Measure.pi (fun _ : Fin J => IC.rrLaw.toMeasure)).real
      {ω | η * J * a ≤ |rrCoverage ω S - J * (IC.influence S / Fintype.card V)|} ≤
        2 * Real.exp (-(η ^ 2 * J * a / 5)) := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hs : ((univ : Finset (Fin J)).card : ℝ) ≤ 2 * J := by
    simp [two_mul]
  simpa [rrCoverage_eq_card_filter] using
    ProbabilityTheory.measure_abs_sum_sub_le_of_bounded IC.rrLaw.toMeasure univ
      (fun Z => if (S ∩ Z).Nonempty then (1 : ℝ) else 0)
      (by intro Z; split <;> simp) (IC.integral_rrHit S) hp ha hj hs hη hη'

end Cslib.GameTheory.Network.IndependentCascadeModel
