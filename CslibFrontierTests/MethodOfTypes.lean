/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.MethodOfTypes

/-! # Client Tests for Method of Types -/

namespace CslibFrontierTests.MethodOfTypes

open Cslib.Probability.PMF Filter

-- Balanced binary 2-type has cardinality 2 (matching 2! / (1! * 1!) = 2).
example :
    let count : Bool → ℕ := fun _ => 1
    (typeClass 2 count).card * ∏ b : Bool, (count b).factorial = Nat.factorial 2 ∧
    (typeClass 2 count).Nonempty := by
  intro count
  have hsum : ∑ b : Bool, count b = 2 := by decide
  exact ⟨typeClass_card_mul_prod_factorial 2 count hsum, typeClass_nonempty 2 count hsum⟩

-- Entropy sandwich on a finite-alphabet empirical distribution.
example {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (N : ℕ) (hN : 0 < N)
    (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    let P := empiricalPMF N hN count hsum
    ((N + 1 : ℝ) ^ (Fintype.card Ω))⁻¹ * (2 : ℝ) ^ ((N : ℝ) * entropy P) ≤
      ((typeClass N count).card : ℝ) ∧
    ((typeClass N count).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * entropy P) :=
  typeClass_entropy_sandwich N hN count hsum

-- Pointwise convergence of floor-rounded empirical distributions.
example (P : PMF Bool) (b : Bool) :
    Tendsto (fun k : ℕ =>
      (empiricalPMF (k + 1) (Nat.succ_pos k) (roundCount P false (k + 1))
        (roundCount_sum P false (k + 1)) b).toReal) atTop (nhds ((P b).toReal)) :=
  tendsto_empiricalPMF_roundCount P false b

end CslibFrontierTests.MethodOfTypes
