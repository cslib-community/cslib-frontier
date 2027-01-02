/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Log likelihood ratios through an intermediate law
-/

public section

namespace Cslib.Probability

open MeasureTheory

/-- Decompose the log likelihood ratio along a chain of dominating measures. -/
theorem llr_eq_add_of_absolutelyContinuous {α : Type*} [MeasurableSpace α]
    {P Q R : Measure α} [SigmaFinite P] [SigmaFinite Q] [SigmaFinite R]
    (hp : P ≪ Q) (ha : Q ≪ R) :
    llr P R =ᵐ[P] llr P Q + llr Q R := by
  filter_upwards [(hp.trans ha).ae_le (Measure.rnDeriv_mul_rnDeriv (κ := R) hp),
    Measure.rnDeriv_pos hp, hp.ae_le (Measure.rnDeriv_pos ha),
    hp.ae_le (Measure.rnDeriv_ne_top P Q), (hp.trans ha).ae_le (Measure.rnDeriv_ne_top Q R)]
    with x hx h₁ h₂ h₃ h₄
  simp only [Pi.mul_apply] at hx
  simp only [llr_def, Pi.add_apply, ← hx, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos h₁.ne' h₃).ne' (ENNReal.toReal_pos h₂.ne' h₄).ne']

end Cslib.Probability
