/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.PMF.Simplex
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Probability.PMF.Simplex`

Concrete witnesses exercising `projectToPMF`, `dist_projectToPMF_le`, and
`dist_projectToPMF_le_half_of_sum_eq_one` on signed quasi-distributions over `Bool` (both
unit-sum and non-unit-sum, including the all-nonpositive fallback branch).
-/

namespace CslibFrontierTests.Probability.PMF.Simplex

open Cslib.Probability.PMF
open scoped Cslib.Probability.PMF

/-- Concrete signed quasi-distribution bounds on `Bool`:
* unit-sum quasi-distribution `(6 / 5, -1 / 5)` achieves the sharp `1 / 2` bound against
  `(3 / 4, 1 / 4)`;
* non-unit-sum signed quasi-distribution `(1 / 2, -1 / 4)` satisfies `dist_projectToPMF_le`;
* all-nonpositive quasi-distribution `(-1 / 2, -1 / 2)` falls back cleanly under
  `dist_projectToPMF_le`. -/
example :
    let p : PMF Bool := ofRealWeights (w := fun b => if b then 3 / 4 else 1 / 4)
      ⟨fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩
    let qUnit : Bool → ℝ := fun b => if b then 6 / 5 else -1 / 5
    let qSigned : Bool → ℝ := fun b => if b then 1 / 2 else -1 / 4
    let qNeg : Bool → ℝ := fun _ => -1 / 2
    dist p (projectToPMF qUnit) ≤ (1 / 2 : ℝ) * (9 / 10) ∧
    dist p (projectToPMF qSigned) ≤ 3 / 4 ∧
    dist p (projectToPMF qNeg) ≤ 2 := by
  intro p qUnit qSigned qNeg
  have hp_true : (p true).toReal = 3 / 4 := by
    simp only [p, ofRealWeights_toReal, ↓reduceIte]
  have hp_false : (p false).toReal = 1 / 4 := by
    simp only [p, ofRealWeights_toReal, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · have hsum : ∑ b : Bool, qUnit b = 1 := by
      rw [Fintype.sum_bool]; simp only [qUnit, ↓reduceIte, Bool.false_eq_true]; norm_num
    refine (dist_projectToPMF_le_half_of_sum_eq_one p qUnit hsum).trans_eq ?_
    rw [Fintype.sum_bool, hp_true, hp_false]
    simp only [qUnit, ↓reduceIte, Bool.false_eq_true]
    norm_num
  · refine (dist_projectToPMF_le p qSigned).trans_eq ?_
    rw [Fintype.sum_bool, hp_true, hp_false]
    simp only [qSigned, ↓reduceIte, Bool.false_eq_true]
    norm_num
  · refine (dist_projectToPMF_le p qNeg).trans_eq ?_
    rw [Fintype.sum_bool, hp_true, hp_false]
    simp only [qNeg]
    norm_num

end CslibFrontierTests.Probability.PMF.Simplex
