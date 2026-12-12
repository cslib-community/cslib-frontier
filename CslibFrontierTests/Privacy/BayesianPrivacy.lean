/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Privacy.DifferentialPrivacy.BayesianPrivacy
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse

/-!
# Bayesian privacy witnesses

* Forward check: applying `DifferentiallyPrivate.closeTo_conditionalSnd_prior` to
  `randomizedResponse` (`ε = ln 3`) yields statistical distance at most `1 - 1 / 9 = 8 / 9 < 1`.
* Converse check: on `randomizedResponse` at the boundary `ε = 1 / 4`,
  `apply_le_of_closeTo_conditionalSnd` recovers the tight multiplicative factor `3`.
-/

namespace CslibFrontierTests.Privacy.BayesianPrivacy

open Cslib Cslib.Privacy
open scoped ENNReal

/-- On `randomizedResponse` (`ε = ln 3`), Proposition 1.6 gives a nontrivial bound `8 / 9 < 1`
between the posterior and the uniform prior after observing `true`. -/
example :
    Probability.CloseTo
      (Probability.PMF.conditionalSnd
        ((Probability.PMF.uniformOfFintype Bool).bind fun b =>
          (ProbComp.eval (randomizedResponse b)).map (·, b)) true)
      (Probability.PMF.uniformOfFintype Bool)
      (ENNReal.ofReal (8 / 9)) := by
  have hy : true ∈ (((Probability.PMF.uniformOfFintype Bool).bind fun b =>
      (ProbComp.eval (randomizedResponse b)).map (·, b)).map Prod.fst).support := by
    rw [PMF.mem_support_iff]
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply,
      Probability.PMF.uniformOfFintype_apply, eval_randomizedResponse_apply]
  have h := differentiallyPrivate_randomizedResponse.closeTo_conditionalSnd_prior
    (fun _ _ _ => trivial) (Probability.PMF.uniformOfFintype Bool) (x₀ := false)
    (fun _ _ => trivial) hy
  refine h.mono (ENNReal.ofReal_le_ofReal ?_)
  rw [show -(2 * Real.log 3) = Real.log ((3 : ℝ) ^ (-2 : ℤ)) by rw [Real.log_zpow]; push_cast; ring,
    Real.exp_log (by positivity)]
  norm_num

/-- On `randomizedResponse` at the boundary `ε = 1 / 4`, Proposition 1.7 recovers the exact
likelihood ratio `(1 + 1 / 2) / (1 - 1 / 2) = 3` between `true` and `false` at output `true`. -/
example :
    ProbComp.eval (randomizedResponse true) true ≤
      3 * ProbComp.eval (randomizedResponse false) true := by
  let M : Bool → PMF Bool := fun b => ProbComp.eval (randomizedResponse b)
  let jR := (twoPointPrior false true).bind fun p => (M p.1).map (·, p.1)
  let jI := (twoPointPrior false true).bind fun p => (M p.2).map (·, p.1)
  have hclose : Probability.CloseTo
      (Probability.PMF.conditionalSnd jR true)
      (Probability.PMF.conditionalSnd jI true)
      (ENNReal.ofReal (1 / 4)) := by
    have hR (b : Bool) :
        Probability.PMF.conditionalSnd jR true b = if b then 3 / 4 else 4⁻¹ := by
      have hm : true ∈ (jR.map Prod.fst).support := by
        simp [jR, M, twoPointPrior, PMF.map_bind, PMF.map_comp, Function.comp_def,
          Probability.PMF.uniformOfFintype_apply, eval_randomizedResponse_apply]
      have hne : (2⁻¹ * (3 / 4) : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp))
      have hne' : (2⁻¹ * 4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
      rw [Probability.PMF.conditionalSnd_apply _ true hm]
      suffices (2⁻¹ * (if b then 3 / 4 else 4⁻¹) / (2⁻¹ * (3 / 4) + 2⁻¹ * 4⁻¹) : ℝ≥0∞) =
          if b then 3 / 4 else 4⁻¹ by
        cases b <;> simpa [jR, M, twoPointPrior, PMF.map_bind, PMF.map_comp, Function.comp_def,
          PMF.bind_apply, PMF.map_apply, Probability.PMF.uniformOfFintype_apply,
          eval_randomizedResponse_apply] using this
      rw [← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.div_ne_top (by cases b with | false => exact hne' | true => exact hne) (by simp))
        (by cases b <;> finiteness),
        ENNReal.toReal_div, ENNReal.toReal_add hne hne']
      cases b <;> norm_num
    have hI (b : Bool) : Probability.PMF.conditionalSnd jI true b = 2⁻¹ := by
      have hm : true ∈ (jI.map Prod.fst).support := by
        simp [jI, M, twoPointPrior, PMF.map_bind, PMF.map_comp, Function.comp_def,
          eval_randomizedResponse_apply]
      have hhalf : (2⁻¹ * 4⁻¹ / 4⁻¹ : ℝ≥0∞) = 2⁻¹ :=
        ENNReal.mul_div_cancel_right (by simp) (by simp)
      rw [Probability.PMF.conditionalSnd_apply _ true hm]
      cases b <;> simpa [jI, M, twoPointPrior, PMF.map_bind, PMF.map_comp, Function.comp_def,
        PMF.bind_apply, PMF.map_apply, Probability.PMF.uniformOfFintype_apply,
        eval_randomizedResponse_apply] using hhalf
    intro S
    classical
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype,
      Fintype.sum_bool, Fintype.sum_bool, Set.indicator_apply, Set.indicator_apply,
      Set.indicator_apply, Set.indicator_apply, hR, hR, hI, hI]
    simp only [↓reduceIte, Bool.false_eq_true]
    split_ifs <;>
      · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness)]
        norm_num
  have hy₀ : true ∈ (M false).support := by
    simp [M, eval_randomizedResponse_apply]
  have h := (apply_le_of_closeTo_conditionalSnd (by norm_num) (by norm_num) hy₀ hclose).2
  norm_num at h
  exact h

end CslibFrontierTests.Privacy.BayesianPrivacy
