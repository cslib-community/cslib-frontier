/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.PMF.SupportTsum

open Cslib.Probability

/-- Only the score order at `true` is needed to compare the sums over `{true}`. -/
example :
    let p := PMF.uniformOfFintype Bool
    let s : Finset Bool := {true}
    let f : Bool → ℝ := fun b => if b then 0 else 1
    let g : Bool → ℝ := fun b => if b then 1 else 0
    (∑ a ∈ s, (p a).toReal * f a) ≤ (∑ a ∈ s, (p a).toReal * g a) ∧ g false < f false := by
  dsimp only
  constructor
  · apply PMF.sum_toReal_mul_mono_support_on
    intro a ha _
    rw [Finset.mem_singleton] at ha
    subst a
    simp
  · simp
