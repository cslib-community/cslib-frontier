/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.SignRankIntersection.SphericalMeasure

/-!
# Tests for spherical measure and rotational symmetry infrastructure
-/

namespace CslibFrontierTests.Computability.Communication.SignRankIntersection.SphericalMeasure

open MeasureTheory ProbabilityTheory Finset Real Set
open Cslib.Communication.SignRankIntersection

example (d : ℕ) (_hd : 1 ≤ d) : IsProbabilityMeasure (sphereMeasure d) :=
  inferInstance

example {d : ℕ} (_hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ≠ 0) : ‖normalizeVec x‖ = 1 := by
  unfold normalizeVec
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

end CslibFrontierTests.Computability.Communication.SignRankIntersection.SphericalMeasure
