/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.MeasureTheory.Integral.SignedRiesz

/-! The separation pattern of the planned triangle-support density proof: a functional that
vanishes on a family of test functions gives two finite measures with equal integrals on the
family. -/

open MeasureTheory

example {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (L : C(X, ℝ) →L[ℝ] ℝ) (S : Set C(X, ℝ)) (hS : ∀ g ∈ S, L g = 0) :
    ∃ μ ν : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ g ∈ S, ∫ x, g x ∂μ = ∫ x, g x ∂ν := by
  obtain ⟨μ, ν, hμ, hν, hL⟩ := Cslib.exists_measures_sub_integral L
  exact ⟨μ, ν, hμ, hν, fun g hg => sub_eq_zero.mp ((hL g).symm.trans (hS g hg))⟩
