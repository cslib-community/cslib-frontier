/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.Foundations.CryptoNotes.LinearAlgebra.Convexity
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # The inequalities of Jensen, Hölder and Minkowski

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Real _root_.Finset

variable {α ι : Type*} {s : Set ℝ} {f : ℝ → ℝ} {X Y : α → ℝ} {p q : ℝ}

open _root_.ConcaveOn Cslib.CryptoNotes.ConcaveOn in
/-- **Jensen's inequality** for a concave function. -/
theorem ConcaveOn.ex_le_map (hf : ConcaveOn ℝ s f) (μ : Law α) (h : ∀ a ∈ μ.support, X a ∈ s) :
    (μ.ex fun a => f (X a)) ≤ f (μ.ex X) := by
  simpa only [Law.ex_eq_sum_support] using ConcaveOn.le_map_sum_mul hf (fun a _ =>
      μ.mass_nonneg a) μ.sum_support_mass h

namespace Law

variable (μ : Law α)

theorem jensen_log (h : ∀ a ∈ μ.support, 0 < X a) : (μ.ex fun a => log (X a)) ≤ log (μ.ex X) :=
  ConcaveOn.ex_le_map concaveOn_log_Ioi μ h
/-! ## Comparing moments -/

end Law

end Cslib.CryptoNotes
