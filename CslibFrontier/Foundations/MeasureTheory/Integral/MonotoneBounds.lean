/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Endpoint rectangle bounds for integrals of monotone and antitone functions

Elementary two-sided rectangle bounds for interval integrals of functions that are monotone or
antitone on a closed interval `[a, b]` with `a ≤ b`:

* `MonotoneOn.intervalIntegral_bounds`: `(b - a) * f a ≤ ∫ t in a..b, f t ≤ (b - a) * f b`.
* `AntitoneOn.intervalIntegral_bounds`: `(b - a) * f b ≤ ∫ t in a..b, f t ≤ (b - a) * f a`.
-/

open MeasureTheory intervalIntegral

public section

/-- For `f` monotone on `[a, b]` with `a ≤ b`,
`(b - a) * f a ≤ ∫ t in a..b, f t ≤ (b - a) * f b`. -/
theorem MonotoneOn.intervalIntegral_bounds {f : ℝ → ℝ} {a b : ℝ} (hf : MonotoneOn f (Set.Icc a b))
    (hab : a ≤ b) :
    (b - a) * f a ≤ ∫ t in a..b, f t ∧ ∫ t in a..b, f t ≤ (b - a) * f b := by
  have hint : IntervalIntegrable f volume a b := (Set.uIcc_of_le hab ▸ hf).intervalIntegrable
  refine ⟨?_, ?_⟩
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      integral_mono_on hab intervalIntegrable_const hint fun _ ht => hf ⟨le_rfl, hab⟩ ht ht.1
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      integral_mono_on hab hint intervalIntegrable_const fun _ ht => hf ht ⟨hab, le_rfl⟩ ht.2

/-- For `f` antitone on `[a, b]` with `a ≤ b`,
`(b - a) * f b ≤ ∫ t in a..b, f t ≤ (b - a) * f a`. -/
theorem AntitoneOn.intervalIntegral_bounds {f : ℝ → ℝ} {a b : ℝ} (hf : AntitoneOn f (Set.Icc a b))
    (hab : a ≤ b) :
    (b - a) * f b ≤ ∫ t in a..b, f t ∧ ∫ t in a..b, f t ≤ (b - a) * f a := by
  have ⟨h1, h2⟩ := hf.neg.intervalIntegral_bounds hab
  simp only [intervalIntegral.integral_neg, mul_neg, neg_le_neg_iff] at h1 h2
  exact ⟨h2, h1⟩
