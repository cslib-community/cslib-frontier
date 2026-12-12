/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Guessing an independent uniform secret

A predictor whose view is independent of a uniformly random secret `s : α` guesses `s` with
probability exactly `(Fintype.card α)⁻¹`, whatever the view distribution and the randomized
predictor are. Concrete unpredictability bounds reduce to this statement once the secret has been
separated from the adversary's view.

## Main results

* `Cslib.Crypto.Game.succProbability_bind_uniformOfFintype_decide_eq`: exact success probability
  `(Fintype.card α)⁻¹` of guessing a uniform secret from an independent view.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped ENNReal NNReal

/-- Guessing a uniform draw `s ← PMF.uniformOfFintype α` from an independent auxiliary view
`v ← μ` succeeds with exact probability `(Fintype.card α : ℝ≥0)⁻¹`. -/
theorem succProbability_bind_uniformOfFintype_decide_eq {α β : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] (μ : PMF β) (A : β → PMF α) :
    succProbability
      (μ.bind fun v => (PMF.uniformOfFintype α).bind fun s =>
        (A v).map fun s' => decide (s' = s)) = (Fintype.card α : ℝ≥0)⁻¹ := by
  have htrue :
      (μ.bind fun v => (PMF.uniformOfFintype α).bind fun s =>
        (A v).map fun s' => decide (s' = s)) true = (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply]
    have hinner (v : β) :
        ((PMF.uniformOfFintype α).bind fun s =>
          (A v).map fun s' => decide (s' = s)) true = (Fintype.card α : ℝ≥0∞)⁻¹ := by
      change ((PMF.uniformOfFintype α).bind fun s =>
        (A v).bind fun s' => PMF.pure (decide (s' = s))) true = _
      rw [PMF.bind_comm, PMF.bind_apply]
      simp_rw [Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true,
        ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

end Cslib.Crypto.Game
